import Mathlib
namespace Q473Plus.Effect.RankTables
open InnerProductSpace Module
set_option maxHeartbeats 800000 in
theorem gram_volume_le {r : ℕ} {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (w : Fin r → V) : Real.sqrt |(Matrix.gram ℝ w).det| ≤ ∏ i, ‖w i‖ := by
  by_cases h : (Matrix.gram ℝ w).det = 0
  · rw [h,abs_zero,Real.sqrt_zero]
    exact Finset.prod_nonneg (fun i _ => norm_nonneg _)
  have li := Matrix.linearIndependent_of_det_gram_ne_zero h
  let S := Submodule.span ℝ (Set.range w)
  let : FiniteDimensional ℝ S := Module.Finite.of_fg (Submodule.fg_span (Set.finite_range w))
  let v : Fin r → S := fun i => ⟨w i,Submodule.subset_span (Set.mem_range_self i)⟩
  have hd : finrank ℝ S = Fintype.card (Fin r) := finrank_span_eq_card li
  let b : OrthonormalBasis (Fin r) ℝ S := gramSchmidtOrthonormalBasis hd v
  have hb : b.toBasis.det v = ∏ i, inner ℝ (b i) (v i) := gramSchmidtOrthonormalBasis_det hd v
  have hg : Matrix.gram ℝ w = Matrix.gram ℝ v := rfl
  rw [hg,Matrix.gram_eq_conjTranspose_mul b,Matrix.det_mul,Matrix.det_conjTranspose,
    star_trivial,← sq,abs_of_nonneg (sq_nonneg _),Real.sqrt_sq_eq_abs]
  have mat : (Matrix.of fun i j => b.repr (v j) i) = b.toBasis.toMatrix v := by ext; rfl
  rw [mat,← Module.Basis.det_apply]
  rw [hb,Finset.abs_prod]
  refine Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _) (fun i _ => ?_)
  have hi := abs_real_inner_le_norm (b i) (v i)
  rw [b.orthonormal.1 i,one_mul] at hi
  exact hi
end Q473Plus.Effect.RankTables
