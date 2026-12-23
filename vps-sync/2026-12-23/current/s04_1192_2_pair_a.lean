import Mathlib

namespace Q473.CE74.Symbolic1192A

variable {V D S : Type*}

/-- Finite unfolding, counting repeated occurrences as separate subtrees. -/
inductive FiniteTree (children : V → List V) : V → Prop where
  | node (v : V) (subtrees : ∀ w ∈ children v, FiniteTree children w) :
      FiniteTree children v

def Branch (children : V → List V) (root : V) (p : ℕ → V) : Prop :=
  p 0 = root ∧ ∀ n, p (n + 1) ∈ children (p n)

theorem finite_of_no_branch (children : V → List V) (root : V)
    (none : ∀ p, ¬ Branch children root p) : FiniteTree children root := by
  classical
  by_contra h
  let Bad := {v : V // ¬ FiniteTree children v}
  have descend : ∀ v : Bad, ∃ w : Bad, w.val ∈ children v.val := by
    intro v
    by_contra fail
    apply v.property
    apply FiniteTree.node
    intro w hw
    by_contra bad
    exact fail ⟨⟨w, bad⟩, hw⟩
  let nextBad : Bad → Bad := fun v => Classical.choose (descend v)
  let path : ℕ → Bad := Nat.rec (motive := fun _ => Bad) ⟨root, h⟩
    (fun _ v => nextBad v)
  apply none (fun n => (path n).val)
  exact ⟨rfl, fun n => Classical.choose_spec (descend (path n))⟩

/-- D indexes field specializations. A realized edge agrees with the
deterministic transition, whose failure represents termination. -/
theorem specialization_finite (children : V → List V) (root : V)
    (compatible : D → V → V → Prop) (specialize : D → V → S)
    (step : D → S → Option S) (run : D → ℕ → Option S)
    (initial : ∀ d, run d 0 = some (specialize d root))
    (advance : ∀ d n, run d (n + 1) = (run d n).bind (step d))
    (consistent : ∀ d v w, w ∈ children v → compatible d v w →
      step d (specialize d v) = some (specialize d w))
    (realize : ∀ p, Branch children root p →
      ∃ d, ∀ n, compatible d (p n) (p (n + 1)))
    (halts : ∀ d, ∃ n, run d n = none) :
    (∀ p, ¬ Branch children root p) ∧ FiniteTree children root := by
  have exclusion : ∀ p, ¬ Branch children root p := by
    intro p hp
    obtain ⟨d, hd⟩ := realize p hp
    have agreement : ∀ n, run d n = some (specialize d (p n)) := by
      intro n
      induction n with
      | zero => rw [hp.1, initial]
      | succ n ih =>
        rw [advance, ih]
        exact consistent d _ _ (hp.2 n) (hd n)
    obtain ⟨n, hn⟩ := halts d
    rw [agreement n] at hn
    cases hn
  exact ⟨exclusion, finite_of_no_branch children root exclusion⟩

end Q473.CE74.Symbolic1192A
