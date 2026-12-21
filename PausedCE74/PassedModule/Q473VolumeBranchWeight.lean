import Mathlib
open Module Filter
namespace Q473Plus.Cad
theorem volume_branch_intersection_weight
    {K C : Type} [Field K] (marked : Finset C) (e deg : C → ℕ)
    (O : ∀ y, Fin (e y) → Type)
    [∀ y j, AddCommGroup (O y j)] [∀ y j, Module K (O y j)]
    (basis : ∀ y j, Module.Basis (Fin (deg y)) K (O y j))
    (intersection : ℝ) :
    (∑ y ∈ marked, ∑ j : Fin (e y), intersection * (finrank K (O y j) : ℝ)) =
    intersection * ((∑ y ∈ marked, e y * deg y : ℕ) : ℝ) := by
  classical
  rw [Nat.cast_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun y _ => ?_
  have rank (j : Fin (e y)) : finrank K (O y j) = deg y := by
    rw [Module.finrank_eq_card_basis (basis y j), Fintype.card_fin]
  simp only [rank, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_mul]
  ring
end Q473Plus.Cad
