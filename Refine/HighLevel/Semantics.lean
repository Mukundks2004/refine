import Refine.HighLevel.CostModel

namespace Refine.HighLevel

def Index.eval (n : Nat) (env : List Nat) : Index → Nat
  | .const k => k
  | .size => n
  | .bound k => env[k]?.getD 0
  | .add a b => a.eval n env + b.eval n env
  | .sub a b => a.eval n env - b.eval n env

def WordOp.eval (op : WordOp) (a b : BitVec 32) : BitVec 32 :=
  match op with
  | .sub => a - b
  | .mul => a * b
  | .div => a.udiv b
  | .rem => a.umod b
  | .bitAnd => a.and b
  | .bitOr => a.or b
  | .bitXor => a.xor b
  | .shiftLeft => a.shiftLeft b.toNat
  | .shiftRight => a.ushiftRight b.toNat

def Word.eval (n : Nat) (env : List Nat) (s : State) : Word → BitVec 32
  | .const v => v
  | .local k => s.locals k
  | .load i => s.mem (i.eval n env)
  | .add a b => a.eval n env s + b.eval n env s
  | .binary op a b => op.eval (a.eval n env s) (b.eval n env s)
  | .bitNot a => (a.eval n env s).not

def SignedIndex.eval (n : Nat) (env : List Nat) (s : State) : SignedIndex → Int
  | .const v => v
  | .size => Int.ofNat n
  | .bound k => Int.ofNat (env[k]?.getD 0)
  | .local k => s.indices k
  | .word a => Int.ofNat (a.eval n env s).toNat
  | .add a b => a.eval n env s + b.eval n env s
  | .sub a b => a.eval n env s - b.eval n env s
  | .mul a b => a.eval n env s * b.eval n env s
  | .div a b => Int.tdiv (a.eval n env s) (b.eval n env s)
  | .rem a b => Int.tmod (a.eval n env s) (b.eval n env s)
  | .neg a => -a.eval n env s

def Test.eval (n : Nat) (env : List Nat) (s : State) : Test → Bool
  | .lt a b => a.eval n env s < b.eval n env s
  | .eq a b => decide (a.eval n env s = b.eval n env s)
  | .nonzero a => !(decide (a.eval n env s = 0))
  | .not a => !(a.eval n env s)
  | .and a b => a.eval n env s && b.eval n env s
  | .or a b => a.eval n env s || b.eval n env s
  | .indexLt a b => a.eval n env s < b.eval n env s
  | .indexEq a b => decide (a.eval n env s = b.eval n env s)

def scalarCast (width : Nat) (signed : Bool) (value : Int) : Int :=
  if width = 0 then value
  else if width = 1 then if value = 0 then 0 else 1
  else if signed then (BitVec.ofInt width value).toInt
  else Int.ofNat (BitVec.ofInt width value).toNat

def ScalarTarget.read (s : State) : ScalarTarget → Int
  | .word k => Int.ofNat (s.locals k).toNat
  | .index k => s.indices k
  | .scalar k => s.scalars k

def ScalarTarget.write (s : State) (value : Int) : ScalarTarget → State
  | .word k => { s with locals := fun j =>
      if j = k then BitVec.ofInt 32 value else s.locals j }
  | .index k => { s with indices := fun j => if j = k then value else s.indices j }
  | .scalar k => { s with scalars := fun j => if j = k then value else s.scalars j }

def ScalarOp.eval (op : ScalarOp) (a b : Int) : Int :=
  match op with
  | .add => a + b
  | .sub => a - b
  | .mul => a * b
  | .div => Int.tdiv a b
  | .rem => Int.tmod a b
  | .bitAnd => Int.ofNat ((BitVec.ofInt 64 a).and (BitVec.ofInt 64 b)).toNat
  | .bitOr => Int.ofNat ((BitVec.ofInt 64 a).or (BitVec.ofInt 64 b)).toNat
  | .bitXor => Int.ofNat ((BitVec.ofInt 64 a).xor (BitVec.ofInt 64 b)).toNat
  | .shiftLeft => a * (2 ^ b.toNat)
  | .shiftRight => a.shiftRight b.toNat
  | .lt => if a < b then 1 else 0
  | .le => if a ≤ b then 1 else 0
  | .gt => if a > b then 1 else 0
  | .ge => if a ≥ b then 1 else 0
  | .eq => if a = b then 1 else 0
  | .ne => if a ≠ b then 1 else 0

-- Scalar evaluation carries the raw binary64 bits in its existing Int result.
private def decodeDouble (bits : Int) : Float.Model :=
  Float.Model.ofBits (UInt64.ofNat bits.toNat)

private def encodeDouble (value : Float.Model) : Int :=
  Int.ofNat value.toBits.toNat

def DoubleOp.eval (op : DoubleOp) (a b : Int) : Int :=
  let left := decodeDouble a
  let right := decodeDouble b
  match op with
  | .add => encodeDouble (left + right)
  | .sub => encodeDouble (left - right)
  | .mul => encodeDouble (left * right)
  | .div => encodeDouble (left / right)
  | .lt => if left < right then 1 else 0
  | .le => if left ≤ right then 1 else 0
  | .gt => if right < left then 1 else 0
  | .ge => if right ≤ left then 1 else 0
  | .eq => if left == right then 1 else 0
  | .ne => if left == right then 0 else 1

private def convertDouble (width : Nat) (signed : Bool) (bits : Int) : Int :=
  if width = 1 then DoubleOp.ne.eval bits 0
  else scalarCast width signed ((decodeDouble bits).unpack.toInt 0 0)

def State.readMemory (state : State) (address : Address) : MemoryValue :=
  if address.allocation = 0 && state.inputIsWord then
    .integer 32 false (Int.ofNat (state.mem (address.offset.toNat / 4)).toNat)
  else state.heap.read address

def State.writeMemory (state : State) (address : Address) (value : MemoryValue) : State :=
  if address.allocation = 0 && state.inputIsWord then
    match value with
    | .integer 32 false v =>
      { state with mem := fun i =>
          if i = address.offset.toNat / 4 then BitVec.ofInt 32 v else state.mem i }
    | _ => state
  else { state with heap := state.heap.write address value }

def State.allocate (state : State) (size : Nat) : State × Address :=
  let address := Address.allocated state.allocations.next
  ({ state with
      heap := state.heap.forgetAllocation address.allocation
      allocations := {
        next := state.allocations.next + 1
        liveSize := fun id =>
          if id = address.allocation then some size else state.allocations.liveSize id } },
    address)

def State.deallocate (state : State) (address : Option Address) : State :=
  match address with
  | none => state
  | some a =>
    if a.offset = 0 && a.allocation % 3 = 2 && (state.allocations.liveSize a.allocation).isSome then
      { state with
          heap := state.heap.forgetAllocation a.allocation
          allocations := { state.allocations with liveSize := fun id =>
            if id = a.allocation then none else state.allocations.liveSize id } }
    else state

@[simp] theorem State.allocate_liveSize (state : State) (size : Nat) :
    (state.allocate size).1.allocations.liveSize (state.allocate size).2.allocation = some size := by
  simp [State.allocate]

@[simp] theorem State.allocate_read (state : State) (size : Nat) (offset : Int) :
    (state.allocate size).1.readMemory ((state.allocate size).2.advance offset) = .uninitialized := by
  simp [State.allocate, State.readMemory, Address.advance, Address.allocated,
    Memory.read, Memory.forgetAllocation]

@[simp] theorem State.readLocal_writeLocal_same (state : State) (site : Nat) (offset : Int)
    (value : MemoryValue) :
    (state.writeMemory (Address.local site offset) value).readMemory (Address.local site offset) =
      value := by
  simp [State.writeMemory, State.readMemory, Address.local, Memory.read_write_same]

@[simp] theorem State.frames_writeMemory (state : State) (address : Address) (value : MemoryValue) :
    (state.writeMemory address value).frames = state.frames := by
  unfold State.writeMemory
  split
  · split <;> rfl
  · rfl

theorem State.readLocal_writeLocal_other (state : State) (site other : Nat) (offset off : Int)
    (value : MemoryValue) (hne : other ≠ site) :
    (state.writeMemory (Address.local site offset) value).readMemory (Address.local other off) =
      state.readMemory (Address.local other off) := by
  have haddr : Address.local other off ≠ Address.local site offset := by
    intro h
    have eq := congrArg Address.allocation h
    simp [Address.local] at eq
    omega
  have nonzero (s : Nat) (o : Int) : (Address.local s o).allocation ≠ 0 := by
    simp [Address.local]
  simp [State.writeMemory, State.readMemory, nonzero, Memory.read_write_other, haddr]

def MemoryValue.scalar : MemoryValue → Int
  | .integer _ _ value | .index value => value
  | .binary64 bits => Int.ofNat bits.toNat
  | _ => 0

@[simp] theorem MemoryValue.scalar_index (value : Int) : (MemoryValue.index value).scalar = value := rfl

def MemoryValue.address : MemoryValue → Option Address
  | .pointer address => address
  | _ => none

@[simp] theorem State.frames_readMemory_irrel (state : State) (frames : Frames) (address : Address) :
    ({ state with frames := frames }).readMemory address = state.readMemory address := rfl

mutual

def Scalar.eval (n : Nat) (env : List Nat) : Scalar → State → State × Int
  | .const v, s => (s, v)
  | .word a, s => (s, Int.ofNat (a.eval n env s).toNat)
  | .index a, s => (s, a.eval n env s)
  | .local k, s => (s, s.scalars k)
  | .cast width signed a, s =>
    let result := a.eval n env s
    (result.1, scalarCast width signed result.2)
  | .boolean a, s =>
    let result := a.eval n env s
    (result.1, if result.2 = 0 then 0 else 1)
  | .neg a, s =>
    let result := a.eval n env s
    (result.1, -result.2)
  | .indexNeg a, s =>
    let result := a.eval n env s
    (result.1, -result.2)
  | .bitNot a, s =>
    let result := a.eval n env s
    (result.1, -result.2 - 1)
  | .not a, s =>
    let result := a.eval n env s
    (result.1, if result.2 = 0 then 1 else 0)
  | .binary op a b, s =>
    let left := a.eval n env s
    let right := b.eval n env left.1
    (right.1, op.eval left.2 right.2)
  | .indexBinary op a b, s =>
    let left := a.eval n env s
    let right := b.eval n env left.1
    (right.1, op.eval left.2 right.2)
  | .and a b, s =>
    let left := a.eval n env s
    if left.2 = 0 then (left.1, 0)
    else
      let right := b.eval n env left.1
      (right.1, if right.2 = 0 then 0 else 1)
  | .or a b, s =>
    let left := a.eval n env s
    if left.2 ≠ 0 then (left.1, 1)
    else
      let right := b.eval n env left.1
      (right.1, if right.2 = 0 then 0 else 1)
  | .sequence a b, s => b.eval n env (a.eval n env s).1
  | .select test yes no, s =>
    let result := test.eval n env s
    if result.2 ≠ 0 then yes.eval n env result.1 else no.eval n env result.1
  | .account _ a, s => a.eval n env s
  | .assign target a, s =>
    let result := a.eval n env s
    (target.write result.1 result.2, result.2)
  | .increment target width signed decrease post, s =>
    let old := target.read s
    let value := scalarCast width signed (if decrease then old - 1 else old + 1)
    (target.write s value, if post then old else value)
  | .memoryRead address, s =>
    let result := address.eval n env s
    (result.1, result.2.elim 0 (fun a => (result.1.readMemory a).scalar))
  | .memoryWrite address width signed marked value, s =>
    let target := address.eval n env s
    let result := value.eval n env target.1
    let converted := if marked then result.2 else scalarCast width signed result.2
    let stored := if marked then MemoryValue.index converted
      else MemoryValue.integer width signed converted
    (target.2.elim result.1 (fun a => result.1.writeMemory a stored), converted)
  | .memoryIncrement address width signed marked decrease post, s =>
    let target := address.eval n env s
    let old := target.2.elim 0 (fun a => (target.1.readMemory a).scalar)
    let next := if decrease then old - 1 else old + 1
    let converted := if marked then next else scalarCast width signed next
    let stored := if marked then MemoryValue.index converted
      else MemoryValue.integer width signed converted
    (target.2.elim target.1 (fun a => target.1.writeMemory a stored),
      if post then old else converted)
  | .memoryModify address op width signed marked markedArithmetic computeWidth computeSigned value, s =>
    let target := address.eval n env s
    let old := target.2.elim 0 (fun a => (target.1.readMemory a).scalar)
    let rhs := value.eval n env target.1
    let left := if markedArithmetic then old else scalarCast computeWidth computeSigned old
    let right := if markedArithmetic then rhs.2 else scalarCast computeWidth computeSigned rhs.2
    let computed := op.eval left right
    let converted := if marked then computed else scalarCast width signed computed
    let stored := if marked then MemoryValue.index converted
      else MemoryValue.integer width signed converted
    (target.2.elim rhs.1 (fun a => rhs.1.writeMemory a stored), converted)
  | .doubleConst bits, s => (s, Int.ofNat bits.toNat)
  | .doubleNeg a, s =>
    let result := a.eval n env s
    (result.1, encodeDouble (-decodeDouble result.2))
  | .doubleTruth a, s =>
    let result := a.eval n env s
    (result.1, DoubleOp.ne.eval result.2 0)
  | .doubleBinary op a b, s =>
    let left := a.eval n env s
    let right := b.eval n env left.1
    (right.1, op.eval left.2 right.2)
  | .intToDouble a, s =>
    let result := a.eval n env s
    (result.1, encodeDouble (Float.Model.ofInt result.2))
  | .doubleToInt width signed a, s =>
    let result := a.eval n env s
    (result.1, convertDouble width signed result.2)
  | .doubleMemoryWrite address value, s =>
    let target := address.eval n env s
    let result := value.eval n env target.1
    let stored := MemoryValue.binary64 (UInt64.ofNat result.2.toNat)
    (target.2.elim result.1 (fun a => result.1.writeMemory a stored), result.2)
  | .doubleMemoryModify address op format post value, s =>
    let target := address.eval n env s
    let old := target.2.elim 0 (fun a => (target.1.readMemory a).scalar)
    let rhs := value.eval n env target.1
    let left := match format with
      | .binary64 => old
      | .integer .. => encodeDouble (Float.Model.ofInt old)
    let computed := op.eval left rhs.2
    let stored := match format with
      | .binary64 => MemoryValue.binary64 (UInt64.ofNat computed.toNat)
      | .integer width signed marked =>
        if marked then .index (convertDouble 0 true computed)
        else .integer width signed (convertDouble width signed computed)
    (target.2.elim rhs.1 (fun a => rhs.1.writeMemory a stored), if post then old else stored.scalar)
  | .pointerNonzero pointer, s =>
    let result := pointer.eval n env s
    (result.1, if result.2.isSome then 1 else 0)
  | .pointerEqual left right, s =>
    let first := left.eval n env s
    let second := right.eval n env first.1
    (second.1, if first.2 = second.2 then 1 else 0)
  | .pointerCompare op left right, s =>
    let first := left.eval n env s
    let second := right.eval n env first.1
    let value := match first.2, second.2 with
      | some a, some b => if a.allocation = b.allocation then op.eval a.offset b.offset else 0
      | _, _ => 0
    (second.1, value)
  | .pointerDifference left right stride, s =>
    let first := left.eval n env s
    let second := right.eval n env first.1
    let value := match first.2, second.2 with
      | some a, some b =>
        if a.allocation = b.allocation then Int.tdiv (a.offset - b.offset) stride else 0
      | _, _ => 0
    (second.1, value)

def Pointer.eval (n : Nat) (env : List Nat) : Pointer → State → State × Option Address
  | .null, s => (s, none)
  | .address address, s => (s, some address)
  | .frameAddress callee site offset, s =>
    (s, some (Address.local ((if callee then s.frames.callee else s.frames.base) + site) offset))
  | .allocate size, s =>
    let bytes := size.eval n env s
    let reserved := bytes.1.allocate bytes.2.toNat
    (reserved.1, some reserved.2)
  | .read address, s =>
    let result := address.eval n env s
    (result.1, result.2.bind (fun a => (result.1.readMemory a).address))
  | .write address value, s =>
    let target := address.eval n env s
    let result := value.eval n env target.1
    (target.2.elim result.1 (fun a => result.1.writeMemory a (.pointer result.2)), result.2)
  | .advance address offset stride, s =>
    let base := address.eval n env s
    let displacement := offset.eval n env base.1
    (displacement.1, base.2.map (fun a => a.advance (displacement.2 * stride)))
  | .increment address stride post, s =>
    let target := address.eval n env s
    let old := target.2.bind (fun a => (target.1.readMemory a).address)
    let next := old.map (fun a => a.advance stride)
    (target.2.elim target.1 (fun a => target.1.writeMemory a (.pointer next)),
      if post then old else next)
  | .modify address offset stride, s =>
    let target := address.eval n env s
    let old := target.2.bind (fun a => (target.1.readMemory a).address)
    let displacement := offset.eval n env target.1
    let next := old.map (fun a => a.advance (displacement.2 * stride))
    (target.2.elim displacement.1 (fun a => displacement.1.writeMemory a (.pointer next)), next)
  | .select test yes no, s =>
    let result := test.eval n env s
    if result.2 ≠ 0 then yes.eval n env result.1 else no.eval n env result.1
  | .afterScalar left right, s => right.eval n env (left.eval n env s).1
  | .afterPointer left right, s => right.eval n env (left.eval n env s).1

end

def State.copyMemory (state : State) (source destination : Address) (offsets : List Int) : State :=
  offsets.foldl (fun result offset =>
    result.writeMemory (destination.advance offset) (state.readMemory (source.advance offset))) state

def runRange (checkCost stepCost : Nat) (step : Nat → State → State × Nat)
    (start : Nat) : Nat → State → State × Nat
  | 0, s => (s, checkCost)
  | count + 1, s =>
    let first := step start s
    let rest := runRange checkCost stepCost step (start + 1) count first.1
    (rest.1, first.2 + rest.2 + checkCost + stepCost)

def run (model : CostModel) (n : Nat) (env : List Nat) : Cmd → State → State × Nat
  | .skip, s => (s, 0)
  | .set k v, s =>
    ({ s with locals := fun j => if j = k then v.eval n env s else s.locals j },
      v.work model n + model.charge n .localWrite)
  | .setIndex k v, s =>
    ({ s with indices := fun j => if j = k then v.eval n env s else s.indices j },
      v.work model n + model.charge n .localWrite)
  | .store i v, s =>
    ({ s with mem := fun j =>
        if j = i.eval n env then v.eval n env s else s.mem j },
      i.work model n + v.work model n + model.charge n .store)
  | .seq a b, s =>
    let first := run model n env a s
    let rest := run model n env b first.1
    (rest.1, first.2 + rest.2)
  | .ite test yes no, s =>
    let chosen :=
      if test.eval n env s then run model n env yes s else run model n env no s
    (chosen.1, test.work model n + model.charge n .branch + chosen.2)
  | .forRange lo hi body, s =>
    let first := lo.eval n env
    let stop := hi.eval n env
    let result := runRange (model.charge n .rangeCheck) (model.charge n .rangeStep)
      (fun i => run model n (i :: env) body) first (stop - first) s
    (result.1, lo.work model n + hi.work model n + result.2)
  | .account events body, s =>
    let result := run model n env body s
    (result.1, eventWork model n events + result.2)
  | .scalarEval e, s =>
    ((e.eval n env s).1, e.work model n)
  | .scalarStore i e, s =>
    let result := e.eval n env s
    ({ result.1 with mem := fun j =>
        if j = i.eval n env then BitVec.ofInt 32 result.2 else result.1.mem j },
      i.work model n + e.work model n + model.charge n .store)
  | .scalarIf e yes no, s =>
    let result := e.eval n env s
    let chosen :=
      if result.2 ≠ 0 then run model n env yes result.1 else run model n env no result.1
    (chosen.1, e.work model n + model.charge n .branch + chosen.2)
  | .memoryCopy destination source offsets, s =>
    let target := destination.eval n env s
    let result := source.eval n env target.1
    let final := match target.2, result.2 with
      | some dest, some src => result.1.copyMemory src dest offsets
      | _, _ => result.1
    (final, destination.work model n + source.work model n +
      offsets.length * (model.charge n .load + model.charge n .store))
  | .pointerEval pointer, s => ((pointer.eval n env s).1, pointer.work model n)
  | .deallocate pointer, s =>
    let result := pointer.eval n env s
    (result.1.deallocate result.2, pointer.work model n + model.charge n .deallocate)

end Refine.HighLevel
