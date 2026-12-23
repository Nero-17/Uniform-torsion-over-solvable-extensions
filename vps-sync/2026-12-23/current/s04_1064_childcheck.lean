import Mathlib

namespace Q473.CE74.ChildCheck1064

abbrev Bits := List Bool

inductive Tree where
  | node (rule : Fin 5) (family payload : Bits) (children : List Tree)

structure Plan where
  families : List Bits
  n : ℕ

abbrev ReadPlan := Fin 5 → Bits → Bits → Plan

def rootFamily : Tree → Bits
  | .node _ f _ _ => f

def arity (r : Fin 5) (p : Plan) : ℕ :=
  match r.val with
  | 0 => 0
  | 1 => p.families.length
  | 2 => 1
  | 3 => 1
  | _ => p.n + 1

def nodes : List Tree → List Tree
  | [] => []
  | .node r f d cs :: ts =>
    .node r f d cs :: (nodes cs ++ nodes ts)
termination_by xs => sizeOf xs
decreasing_by all_goals simp <;> omega

def test (readPlan : ReadPlan) : Tree → Bool
  | .node r f d cs =>
    decide (cs.length = arity r (readPlan r f d)) &&
    decide (cs.map rootFamily = (readPlan r f d).families)

def check (readPlan : ReadPlan) (t : Tree) : Bool :=
  (nodes [t]).all (test readPlan)

theorem check_iff (readPlan : ReadPlan) (t : Tree) :
    check readPlan t = true ↔
      ∀ r f d cs, Tree.node r f d cs ∈ nodes [t] →
        cs.length = arity r (readPlan r f d) ∧
        cs.map rootFamily = (readPlan r f d).families := by
  unfold check
  rw [List.all_eq_true]
  constructor
  · intro h r f d cs hm
    simpa [test] using h (.node r f d cs) hm
  · intro uhu
    intro u hu
    cases u with
    | node r f d cs => simpa [test] using uhu r f d cs hu

theorem reject_position (readPlan : ReadPlan) (t : Tree)
    (r : Fin 5) (f d : Bits) (cs : List Tree) (i : ℕ)
    (here : Tree.node r f d cs ∈ nodes [t])
    (bad : (cs.map rootFamily)[i]? ≠ (readPlan r f d).families[i]?) :
    check readPlan t = false := by
  cases h : check readPlan t with
  | false => rfl
  | true =>
    have eq := ((check_iff readPlan t).mp h r f d cs here).2
    exact False.elim (bad (by rw [eq]))

theorem fifth_zero (fs : List Bits) : arity 4 ⟨fs, 0⟩ = 1 := rfl

end Q473.CE74.ChildCheck1064
