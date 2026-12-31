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

end Refine.HighLevel
