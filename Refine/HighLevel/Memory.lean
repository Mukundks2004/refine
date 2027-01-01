import Std

namespace Refine.HighLevel

structure Address where
  allocation : Nat
  offset : Int
deriving Repr, DecidableEq

def Address.input (allocation : Nat) (offset : Int) : Address :=
  ⟨3 * allocation, offset⟩

def Address.local (site : Nat) (offset : Int) : Address :=
  ⟨3 * site + 1, offset⟩

def Address.allocated (block : Nat) (offset : Int := 0) : Address :=
  ⟨3 * block + 2, offset⟩

theorem Address.input_ne_local (allocation site : Nat) (inputOffset localOffset : Int) :
    Address.input allocation inputOffset ≠ Address.local site localOffset := by
  intro h
  have equal := congrArg Address.allocation h
  simp [Address.input, Address.local] at equal
  omega

theorem Address.allocated_ne_input (block input : Nat) (offset inputOffset : Int) :
    Address.allocated block offset ≠ Address.input input inputOffset := by
  intro h
  have equal := congrArg Address.allocation h
  simp [Address.allocated, Address.input] at equal
  omega

theorem Address.allocated_ne_local (block site : Nat) (offset localOffset : Int) :
    Address.allocated block offset ≠ Address.local site localOffset := by
  intro h
  have equal := congrArg Address.allocation h
  simp [Address.allocated, Address.local] at equal
  omega

def Address.advance (address : Address) (distance : Int) : Address :=
  { address with offset := address.offset + distance }

inductive MemoryValue where
  | uninitialized
  | integer : Nat → Bool → Int → MemoryValue
  | index : Int → MemoryValue
  | binary64 : UInt64 → MemoryValue
  | pointer : Option Address → MemoryValue
deriving Repr, DecidableEq

structure Memory where
  cells : Address → MemoryValue := fun _ => .uninitialized

def Memory.read (memory : Memory) (address : Address) : MemoryValue :=
  memory.cells address

def Memory.write (memory : Memory) (address : Address) (value : MemoryValue) : Memory :=
  { memory with cells := fun other => if other = address then value else memory.cells other }

def Memory.forgetAllocation (memory : Memory) (allocation : Nat) : Memory :=
  { cells := fun address =>
      if address.allocation = allocation then .uninitialized else memory.cells address }

def Memory.copy (memory : Memory) (source destination : Address) (offsets : List Int) : Memory :=
  offsets.foldl (fun result offset =>
    result.write (destination.advance offset) (memory.read (source.advance offset))) memory

theorem Memory.read_write_same (memory : Memory) (address : Address) (value : MemoryValue) :
    (memory.write address value).read address = value := by
  simp [Memory.read, Memory.write]

theorem Memory.read_write_other (memory : Memory) (address other : Address) (value : MemoryValue)
    (h : other ≠ address) : (memory.write address value).read other = memory.read other := by
  simp [Memory.read, Memory.write, h]

end Refine.HighLevel
