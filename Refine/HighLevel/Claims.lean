import Refine.HighLevel.Flow

namespace Refine.HighLevel.Claims

/-- A completed execution, including its output state and modeled work. -/
abbrev Execution := Nat → State → State → Nat → Prop

def cmd (model : CostModel) (program : Cmd) : Execution :=
  fun n initial final cost => run model n [] program initial = (final, cost)

def flow (model : CostModel) (program : Flow) : Execution :=
  fun n initial final cost => ∃ fuel result,
    Flow.execute model n [] fuel program initial = some result ∧
    result.state = final ∧ result.cost = cost

structure Input where
  length : Nat
  state : State

structure Sequence where
  lengths : List Nat
  initial : State
  nonempty : lengths ≠ []

inductive ExecutesSequence (exec : Execution) : List Nat → State → State → Nat → Prop
  | nil (s : State) : ExecutesSequence exec [] s s 0
  | cons {n ns initial middle final first rest} :
    exec n initial middle first →
    ExecutesSequence exec ns middle final rest →
    ExecutesSequence exec (n :: ns) initial final (first + rest)

structure WeightedInput where
  input : Input
  weight : Nat
  positive : 0 < weight

structure Distribution where
  support : List WeightedInput
  nonempty : support ≠ []

def Distribution.mass (d : Distribution) : Nat :=
  (d.support.map WeightedInput.weight).sum

inductive ExecutesSupport (exec : Execution) : List WeightedInput → Nat → Prop
  | nil : ExecutesSupport exec [] 0
  | cons {item rest final cost other} :
    exec item.input.length item.input.state final cost →
    ExecutesSupport exec rest other →
    ExecutesSupport exec (item :: rest) (item.weight * cost + other)

/-- Sizes can be tuples. `scale` defines what it means to go to infinity in this
    domain, and `cofinal` prevents a threshold from excluding all valid inputs. -/
structure Claim (Workload : Type) where
  Size : Type
  scale : Size → Nat
  valid : Size → Workload → Prop
  cofinal : ∀ threshold, ∃ sizes input, threshold ≤ scale sizes ∧ valid sizes input
  growth : Size → Nat

def Upper {Workload : Type} (measured : Workload → Nat → Prop)
    (units : Workload → Nat) (claim : Claim Workload) : Prop :=
  ∃ coefficient threshold, 0 < coefficient ∧
    ∀ sizes input numerator, threshold ≤ claim.scale sizes → claim.valid sizes input →
      measured input numerator → numerator ≤ coefficient * claim.growth sizes * units input

def Lower {Workload : Type} (measured : Workload → Nat → Prop)
    (units : Workload → Nat) (claim : Claim Workload) : Prop :=
  ∃ coefficient threshold, 0 < coefficient ∧
    ∀ sizes, threshold ≤ claim.scale sizes → (∃ input, claim.valid sizes input) →
      ∃ input numerator, claim.valid sizes input ∧ measured input numerator ∧
        claim.growth sizes * units input ≤ coefficient * numerator

def observes (exec : Execution) (input : Input) (cost : Nat) : Prop :=
  ∃ final, exec input.length input.state final cost

def sequenceWork (exec : Execution) (input : Sequence) (cost : Nat) : Prop :=
  ∃ final, ExecutesSequence exec input.lengths input.initial final cost

def expectedWork (exec : Execution) (d : Distribution) (weightedSum : Nat) : Prop :=
  ExecutesSupport exec d.support weightedSum

def WorstCaseUpper (exec : Execution) (claim : Claim Input) : Prop :=
  Upper (observes exec) (fun _ => 1) claim

def WorstCaseTight (exec : Execution) (claim : Claim Input) : Prop :=
  WorstCaseUpper exec claim ∧ Lower (observes exec) (fun _ => 1) claim

def AmortizedUpper (exec : Execution) (claim : Claim Sequence) : Prop :=
  Upper (sequenceWork exec) (fun s => s.lengths.length) claim

def AmortizedTight (exec : Execution) (claim : Claim Sequence) : Prop :=
  AmortizedUpper exec claim ∧ Lower (sequenceWork exec) (fun s => s.lengths.length) claim

def ExpectedUpper (exec : Execution) (claim : Claim Distribution) : Prop :=
  (∀ sizes d, claim.valid sizes d → ∃ weightedSum, expectedWork exec d weightedSum) ∧
    Upper (expectedWork exec) Distribution.mass claim

def ExpectedTight (exec : Execution) (claim : Claim Distribution) : Prop :=
  ExpectedUpper exec claim ∧ Lower (expectedWork exec) Distribution.mass claim

end Refine.HighLevel.Claims
