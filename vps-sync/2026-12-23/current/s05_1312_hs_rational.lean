import s05_1312_real_matrix
import s05_1312_trace_extend

open TensorProduct Module
open scoped InnerProductSpace Matrix

namespace Q473.HSRational1312

-- Transport the real inner product along e, keeping the canonical tensor module.
theorem hs_rational {ι L E : Type*} [Fintype ι] [DecidableEq ι]
    [AddCommGroup L] [Module ℤ L] [Module.Free ℤ L] [Module.Finite ℤ L]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (b : Basis ι ℤ L) (c : Basis ι ℝ (ℝ ⊗[ℤ] L))
    (e : (ℝ ⊗[ℤ] L) ≃ₗ[ℝ] E) (hc : Orthonormal ℝ (fun i => e (c i)))
    (f g : L →ₗ[ℤ] L)
    (hadj : ∀ x y, ⟪e x, e (g.baseChange ℝ y)⟫_ℝ =
      ⟪e (f.baseChange ℝ x), e y⟫_ℝ) :
    algebraMap ℚ ℝ (LinearMap.trace ℚ _ ((g.comp f).baseChange ℚ)) =
      ∑ j, ∑ i, (LinearMap.toMatrix c c (f.baseChange ℝ) i j) ^ 2 ∧
    ∃ P Q : Matrix ι ι ℝ, P * Q = 1 ∧ Q * P = 1 ∧
      (∀ h : L →ₗ[ℤ] L, LinearMap.toMatrix c c (h.baseChange ℝ) =
        P * (LinearMap.toMatrix b b h).map (Int.cast : ℤ → ℝ) * Q) ∧
      algebraMap ℚ ℝ (LinearMap.trace ℚ _ ((g.comp f).baseChange ℚ)) =
        ∑ j, ∑ i, ((P * (LinearMap.toMatrix b b f).map (Int.cast : ℤ → ℝ) * Q) i j) ^ 2 := by
  have coeff (i : ι) (x : ℝ ⊗[ℤ] L) :
      ⟪e (c i), e x⟫_ℝ = c.repr x i := by
    calc
      _ = ⟪e (c i), e (∑ j, c.repr x j • c j)⟫_ℝ := by rw [c.sum_repr]
      _ = _ := by
        simp only [map_sum, map_smul, inner_sum, inner_smul_right,
          orthonormal_iff_ite.mp hc]
        simp
  have trans : LinearMap.toMatrix c c (g.baseChange ℝ) =
      (LinearMap.toMatrix c c (f.baseChange ℝ))ᵀ := by
    ext i j
    rw [Matrix.transpose_apply, LinearMap.toMatrix_apply, LinearMap.toMatrix_apply,
      ← coeff, ← coeff, hadj, real_inner_comm]
  have hs : algebraMap ℚ ℝ (LinearMap.trace ℚ _ ((g.comp f).baseChange ℚ)) =
      ∑ j, ∑ i, (LinearMap.toMatrix c c (f.baseChange ℝ) i j) ^ 2 := by
    rw [(Q473.TraceExtend1312.trace_extend (g.comp f)).2.2,
      LinearMap.baseChange_comp, LinearMap.trace_eq_matrix_trace ℝ c,
      LinearMap.toMatrix_comp c c c, trans]
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply,
      pow_two]
  obtain ⟨P, Q, hp, hq, h⟩ := s05_1312_real_matrix b c
  exact ⟨hs, P, Q, hp, hq, h, by rw [← h f]; exact hs⟩

end Q473.HSRational1312
