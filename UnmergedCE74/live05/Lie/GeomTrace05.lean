import Q473Plus.Effect.Tensor

namespace Q473Plus.Effect.Swap
open Matrix

variable {I : Type} [Fintype I] [DecidableEq I]

/-- In copy r the j-th basis vector is sent to the i-th basis vector
of the same copy. All other basis vectors are killed. -/
def repeatedUnit05 (m : ℕ) (i j : I) :
    Matrix (Fin m × I) (Fin m × I) ℂ :=
  Matrix.of fun a b => if a.1 = b.1 ∧ a.2 = i ∧ b.2 = j then 1 else 0

theorem repeatedUnit05_action (m : ℕ) (i j : I) (v : Fin m × I → ℂ)
    (r : Fin m) (k : I) :
    (repeatedUnit05 m i j *ᵥ v) (r,k) = if k = i then v (r,j) else 0 := by
  classical
  by_cases h : k = i
  · subst k
    rw [Matrix.mulVec, dotProduct, Finset.sum_eq_single (r,j)]
    · simp [repeatedUnit05]
    · rintro ⟨s,l⟩ _ hne
      have no : ¬ (r = s ∧ l = j) := fun h => hne (Prod.ext h.1.symm h.2)
      simp [repeatedUnit05, no]
    · simp
  · simp [Matrix.mulVec, dotProduct, repeatedUnit05, h]

theorem repeatedUnit05_trace (m : ℕ) (i j : I) :
    Matrix.trace (repeatedUnit05 m i j) = if i = j then (m : ℂ) else 0 := by
  classical
  rw [Matrix.trace, Fintype.sum_prod_type]
  by_cases h : i = j
  · subst j
    simp [Matrix.diag, repeatedUnit05]
  · have empty : ∀ k : I, ¬ (k = i ∧ k = j) := fun k hk => h (hk.1.symm.trans hk.2)
    simp [Matrix.diag, repeatedUnit05, empty, h]

theorem repeatedUnit05_trace_pair (m : ℕ) :
    (∀ i : I, Matrix.trace (repeatedUnit05 m i i) = (m : ℂ)) ∧
    ∀ i j : I, i ≠ j → Matrix.trace (repeatedUnit05 m i j) = 0 := by
  constructor
  · intro i
    simp [repeatedUnit05_trace]
  · intro i j hij
    simp [repeatedUnit05_trace, hij]

end Q473Plus.Effect.Swap
