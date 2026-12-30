import Std

/-!
Bounded proof-usability experiment, independent of the existing admitted lemmas.

This is a candidate high-level DSL, not a C translator. Data words are 32-bit;
addresses and lexical loop indices are unbounded naturals. Loops evaluate their
bounds once, bind an index per iteration, and charge for every executed body.
The shared budget theorem bounds interpreter executions, not a guessed formula.
-/

namespace Refine.Feasibility

structure State where
  mem : Nat → BitVec 32
  locals : Nat → BitVec 32

inductive Index where
  | const : Nat → Index
  | size : Index
  | bound : Nat → Index
  | add : Index → Index → Index
  | sub : Index → Index → Index
deriving Repr

def Index.eval (n : Nat) (env : List Nat) : Index → Nat
  | .const k => k
  | .size => n
  | .bound k => env[k]?.getD 0
  | .add a b => a.eval n env + b.eval n env
  | .sub a b => a.eval n env - b.eval n env

def Index.work : Index → Nat
  | .const _ | .size | .bound _ => 1
  | .add a b | .sub a b => a.work + b.work + 1

def Index.upper (n : Nat) (caps : List Nat) : Index → Nat
  | .const k => k
  | .size => n
  | .bound k => caps[k]?.getD 0
  | .add a b => a.upper n caps + b.upper n caps
  | .sub a _ => a.upper n caps

def EnvBound (env caps : List Nat) : Prop :=
  ∀ k : Nat, env[k]?.getD 0 ≤ caps[k]?.getD 0

variable {env caps : List Nat} {n v cap : Nat}

theorem EnvBound.cons (h : EnvBound env caps) (hv : v ≤ cap) :
    EnvBound (v :: env) (cap :: caps) := by
  intro k
  cases k with
  | zero => simpa using hv
  | succ k => simpa using h k

theorem Index.eval_le_upper (h : EnvBound env caps) (a : Index) :
    a.eval n env ≤ a.upper n caps := by
  induction a with
  | const k => exact Nat.le_refl _
  | size => exact Nat.le_refl _
  | bound k => exact h k
  | add a b ha hb => exact Nat.add_le_add ha hb
  | sub a b ha hb => exact Nat.le_trans (Nat.sub_le _ _) ha

inductive Word where
  | const : BitVec 32 → Word
  | local : Nat → Word
  | load : Index → Word
  | add : Word → Word → Word
deriving Repr

def Word.eval (n : Nat) (env : List Nat) (s : State) : Word → BitVec 32
  | .const v => v
  | .local k => s.locals k
  | .load i => s.mem (i.eval n env)
  | .add a b => a.eval n env s + b.eval n env s

def Word.work : Word → Nat
  | .const _ | .local _ => 1
  | .load i => i.work + 1
  | .add a b => a.work + b.work + 1

inductive Test where
  | lt : Word → Word → Test
deriving Repr

def Test.eval (n : Nat) (env : List Nat) (s : State) : Test → Bool
  | .lt a b => a.eval n env s < b.eval n env s

def Test.work : Test → Nat
  | .lt a b => a.work + b.work + 1

inductive Cmd where
  | skip : Cmd
  | set : Nat → Word → Cmd
  | store : Index → Word → Cmd
  | seq : Cmd → Cmd → Cmd
  | ite : Test → Cmd → Cmd → Cmd
  | forRange : Index → Index → Cmd → Cmd
deriving Repr

def runRange (step : Nat → State → State × Nat) (start : Nat) :
    Nat → State → State × Nat
  | 0, s => (s, 1)
  | count + 1, s =>
    let first := step start s
    let rest := runRange step (start + 1) count first.1
    (rest.1, first.2 + rest.2 + 2)

def run (n : Nat) (env : List Nat) : Cmd → State → State × Nat
  | .skip, s => (s, 0)
  | .set k v, s =>
    ({ s with locals := fun j => if j = k then v.eval n env s else s.locals j },
      v.work + 1)
  | .store i v, s =>
    ({ s with mem := fun j =>
        if j = i.eval n env then v.eval n env s else s.mem j },
      i.work + v.work + 1)
  | .seq a b, s =>
    let first := run n env a s
    let rest := run n env b first.1
    (rest.1, first.2 + rest.2)
  | .ite test yes no, s =>
    let chosen := if test.eval n env s then run n env yes s else run n env no s
    (chosen.1, test.work + 1 + chosen.2)
  | .forRange lo hi body, s =>
    let first := lo.eval n env
    let stop := hi.eval n env
    let result := runRange (fun i => run n (i :: env) body) first (stop - first) s
    (result.1, lo.work + hi.work + result.2)

def budget (n : Nat) (caps : List Nat) : Cmd → Nat
  | .skip => 0
  | .set _ v => v.work + 1
  | .store i v => i.work + v.work + 1
  | .seq a b => budget n caps a + budget n caps b
  | .ite test yes no => test.work + 1 + max (budget n caps yes) (budget n caps no)
  | .forRange lo hi body =>
    let cap := hi.upper n caps
    lo.work + hi.work + 1 + cap * (budget n (cap :: caps) body + 2)

theorem runRange_cost_le
    (step : Nat → State → State × Nat) (start count bound : Nat) (s : State)
    (hstep : ∀ i t, start ≤ i → i < start + count → (step i t).2 ≤ bound) :
    (runRange step start count s).2 ≤ 1 + count * (bound + 2) := by
  induction count generalizing start s with
  | zero => simp [runRange]
  | succ count ih =>
    have hfirst := hstep start s (Nat.le_refl _) (by omega)
    have hrest := ih (start + 1) (step start s).1 (by
      intro i t hlo hhi
      apply hstep i t <;> omega)
    simp only [runRange, Nat.add_mul, Nat.one_mul]
    omega

theorem run_cost_le_budget (c : Cmd) (h : EnvBound env caps) (s : State) :
    (run n env c s).2 ≤ budget n caps c := by
  induction c generalizing env caps s with
  | skip => exact Nat.le_refl _
  | set k v => exact Nat.le_refl _
  | store i v => exact Nat.le_refl _
  | seq a b ha hb =>
    exact Nat.add_le_add (ha h s) (hb h (run n env a s).1)
  | ite test yes no hy hn =>
    simp only [run, budget]
    split
    · exact Nat.add_le_add_left (Nat.le_trans (hy h s) (Nat.le_max_left _ _)) _
    · exact Nat.add_le_add_left (Nat.le_trans (hn h s) (Nat.le_max_right _ _)) _
  | forRange lo hi body ih =>
    have hstop := hi.eval_le_upper h (n := n)
    have hrange := runRange_cost_le
      (fun i => run n (i :: env) body) (lo.eval n env)
      (hi.eval n env - lo.eval n env) (budget n (hi.upper n caps :: caps) body) s
      (by
        intro i t hlo hhi
        apply ih (h.cons (show i ≤ hi.upper n caps by omega)) t)
    have hcount : hi.eval n env - lo.eval n env ≤ hi.upper n caps :=
      Nat.le_trans (Nat.sub_le _ _) hstop
    simp only [run, budget]
    have hmul := Nat.mul_le_mul_right
      (budget n (hi.upper n caps :: caps) body + 2) hcount
    omega

def HasComplexity (c : Cmd) (growth : Nat → Nat) : Prop :=
  ∃ coefficient threshold : Nat,
    ∀ n, threshold ≤ n → ∀ s, (run n [] c s).2 ≤ growth n * coefficient

theorem complexity_of_budget (c : Cmd) (growth : Nat → Nat)
    (coefficient threshold : Nat)
    (hbound : ∀ n, threshold ≤ n → budget n [] c ≤ growth n * coefficient) :
    HasComplexity c growth := by
  refine ⟨coefficient, threshold, ?_⟩
  intro n hn s
  exact Nat.le_trans (run_cost_le_budget c (fun _ => Nat.le_refl _) s) (hbound n hn)

def previous : Index := .sub (.bound 0) (.const 1)

def swapAdjacent : Cmd :=
  .seq (.set 0 (.load previous))
    (.seq (.store previous (.load (.bound 0)))
      (.store (.bound 0) (.local 0)))

def bubbleSort : Cmd :=
  .forRange (.const 0) (.sub .size (.const 1))
    (.forRange (.const 1) (.sub .size (.bound 0))
      (.ite (.lt (.load (.bound 0)) (.load previous)) swapAdjacent .skip))

def prefixSum : Cmd :=
  .forRange (.const 1) .size
    (.store (.bound 0) (.add (.load previous) (.load (.bound 0))))

theorem bubbleSort_complexity :
    HasComplexity bubbleSort (fun n => n ^ 2) := by
  apply complexity_of_budget bubbleSort (fun n => n ^ 2) 40 1
  intro n hn
  have hquad : n ≤ n * n := by
    simpa using Nat.mul_le_mul_left n hn
  simp [bubbleSort, swapAdjacent, previous, budget, Index.upper, Index.work,
    Word.work, Test.work, Nat.pow_two, Nat.mul_add, ← Nat.mul_assoc]
  omega

theorem prefixSum_complexity :
    HasComplexity prefixSum (fun n => n) := by
  apply complexity_of_budget prefixSum (fun n => n) 20 1
  intro n hn
  simp [prefixSum, previous, budget, Index.upper, Index.work, Word.work]
  omega

def inputState (values : List (BitVec 32)) : State :=
  { mem := fun i => values[i]?.getD 0, locals := fun _ => 0 }

def observe (c : Cmd) (values : List (BitVec 32)) : List Nat × Nat :=
  let result := run values.length [] c (inputState values)
  ((List.range values.length).map (fun i => (result.1.mem i).toNat), result.2)

#guard (observe bubbleSort []).1 == []
#guard (observe bubbleSort [5, 1, 4, 2, 8]).1 == [1, 2, 4, 5, 8]
#guard (observe bubbleSort [4294967295, 256, 1, 256]).1 ==
  [1, 256, 256, 4294967295]
#guard (observe prefixSum []).1 == []
#guard (observe prefixSum [5, 1, 4, 2, 8]).1 == [5, 6, 10, 12, 20]
#guard (observe prefixSum [4294967295, 1, 2]).1 == [4294967295, 0, 2]
#guard (observe bubbleSort [3, 2, 1]).2 > (observe bubbleSort [1, 2, 3]).2

def smallInputs : Nat → List (List (BitVec 32))
  | 0 => [[]]
  | depth + 1 =>
    [] :: (smallInputs depth).flatMap (fun tail => [0, 1, 2].map (· :: tail))

def comparisonInputs : List (List (BitVec 32)) :=
  smallInputs 4 ++
    [[5, 1, 4, 2, 8], [4294967295, 256, 1, 256], [4294967295, 1, 2],
      [4294967295, 4294967295], [0, 0, 0, 0, 0], [9, 8, 7, 6, 5, 4, 3, 2, 1]]

#eval observe bubbleSort [5, 1, 4, 2, 8]
#eval observe prefixSum [5, 1, 4, 2, 8]
#print axioms bubbleSort_complexity
#print axioms prefixSum_complexity

end Refine.Feasibility

def main : IO Unit := do
  for values in Refine.Feasibility.comparisonInputs do
    for (name, cmd) in
        [("bubble_sort", Refine.Feasibility.bubbleSort),
         ("prefix_sum", Refine.Feasibility.prefixSum)] do
      let result := Refine.Feasibility.observe cmd values
      IO.println s!"CASE|{name}|{values.map BitVec.toNat}|{result.1}|{result.2}"
