import Mathlib

namespace Q473Plus.Lie.Nearby

/-- A single integer controls left multiplication in every finite orthogonal
sum of copies of the regular representation, in the chosen coordinates. -/
theorem regular_basis_bound_D01 {A I : Type} [Ring A] [Algebra ℝ A]
    [Fintype I] [DecidableEq I] (b : Module.Basis I ℝ A) :
    ∃ M : ℕ, 2 ≤ M ∧ ∀ (i : I) (n : ℕ) (x : Fin n → A),
      (∑ j, ‖(EuclideanSpace.equiv I ℝ).symm
        (b.equivFun (b i * x j))‖ ^ 2) ≤
      (M : ℝ) ^ 2 * ∑ j, ‖(EuclideanSpace.equiv I ℝ).symm
        (b.equivFun (x j))‖ ^ 2 := by
  let e : A ≃ₗ[ℝ] EuclideanSpace ℝ I :=
    b.equivFun.trans (EuclideanSpace.equiv I ℝ).symm.toLinearEquiv
  let T : I → EuclideanSpace ℝ I →L[ℝ] EuclideanSpace ℝ I := fun i =>
    (e.toLinearMap.comp ((LinearMap.mul ℝ A (b i)).comp
      e.symm.toLinearMap)).toContinuousLinearMap
  obtain ⟨m, hm⟩ := exists_nat_gt (∑ i, ‖T i‖)
  refine ⟨m + 2, by omega, ?_⟩
  intro i n x
  have h : ‖T i‖ ≤ ((m + 2 : ℕ) : ℝ) := by
    have hi : ‖T i‖ ≤ ∑ k, ‖T k‖ :=
      Finset.single_le_sum (f := fun k => ‖T k‖)
        (fun k _ => norm_nonneg _) (Finset.mem_univ i)
    push_cast
    linarith
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ => ?_
  change ‖e (b i * x j)‖ ^ 2 ≤ ((m + 2 : ℕ) : ℝ) ^ 2 * ‖e (x j)‖ ^ 2
  have he : T i (e (x j)) = e (b i * x j) := by
    change e (b i * e.symm (e (x j))) = _
    rw [e.symm_apply_apply]
  rw [← he, ← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _)
    (((T i).le_opNorm _).trans (mul_le_mul_of_nonneg_right h (norm_nonneg _))) 2

#print axioms regular_basis_bound_D01
end Q473Plus.Lie.Nearby
