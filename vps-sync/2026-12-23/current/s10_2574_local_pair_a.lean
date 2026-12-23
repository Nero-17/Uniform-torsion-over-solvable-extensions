import Mathlib

namespace Q473.Artin2574
open Module

theorem rankOfFactors {K I : Type*} [Field K] [Fintype I]
    (M : Type*) [AddCommGroup M] [Module K M]
    (A F : I → Type*) [∀ i, AddCommGroup (A i)] [∀ i, Module K (A i)]
    [∀ i, FiniteDimensional K (A i)]
    [∀ i, AddCommGroup (F i)] [∀ i, Module K (F i)]
    (decomp : M ≃ₗ[K] (∀ i, A i)) (e : I → ℕ)
    (lengths : ∀ i, ℕ → ℕ)
    (base : ∀ i, lengths i 0 = 0)
    (top : ∀ i, lengths i (e i) = finrank K (A i))
    (step : ∀ i j, j < e i → lengths i (j+1) = lengths i j + finrank K (F i)) :
    finrank K M = ∑ i, e i * finrank K (F i) := by
  rw [decomp.finrank_eq, Module.finrank_pi_fintype]
  refine Finset.sum_congr rfl ?_
  intro i _
  have aux : ∀ j, j ≤ e i → lengths i j = j * finrank K (F i) := by
    intro j
    induction j with
    | zero => intro _; simp [base]
    | succ j ih =>
      intro hj
      rw [step i j hj, ih (Nat.le_of_succ_le hj), Nat.succ_mul]
  exact (top i).symm.trans (aux _ le_rfl)

end Q473.Artin2574