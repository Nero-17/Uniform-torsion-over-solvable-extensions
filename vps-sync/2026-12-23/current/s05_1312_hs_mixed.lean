import s05_1312_hs_rational
import s05_1312_trace_extend

open TensorProduct Module
open scoped InnerProductSpace Matrix

namespace Q473.HSMixed1312

-- Transport the real inner product along e, keeping the canonical tensor module.
theorem hs_mixed {ι L E : Type*} [Fintype ι] [DecidableEq ι]
    [AddCommGroup L] [Module ℤ L] [Module.Free ℤ L] [Module.Finite ℤ L]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (b : Basis ι ℤ L) (c : Basis ι ℝ (ℝ ⊗[ℤ] L))
    (e : (ℝ ⊗[ℤ] L) ≃ₗ[ℝ] E) (hc : Orthonormal ℝ (fun i => e (c i)))
    (f g u v : L →ₗ[ℤ] L)
    (hf : ∀ x y, ⟪e x, e (u.baseChange ℝ y)⟫_ℝ =
      ⟪e (f.baseChange ℝ x), e y⟫_ℝ)
    (hg : ∀ x y, ⟪e x, e (v.baseChange ℝ y)⟫_ℝ =
      ⟪e (g.baseChange ℝ x), e y⟫_ℝ) :
    algebraMap ℚ ℝ (LinearMap.trace ℚ _ ((u.comp g).baseChange ℚ)) =
      ∑ j, ∑ i, LinearMap.toMatrix c c (f.baseChange ℝ) i j *
        LinearMap.toMatrix c c (g.baseChange ℝ) i j ∧
    algebraMap ℚ ℝ (LinearMap.trace ℚ _ ((u.comp g).baseChange ℚ)) =
      algebraMap ℚ ℝ (LinearMap.trace ℚ _ ((v.comp f).baseChange ℚ)) ∧
    algebraMap ℚ ℝ (LinearMap.trace ℚ _ ((u.comp g).baseChange ℚ)) =
      algebraMap ℤ ℝ (LinearMap.trace ℤ L (u.comp g)) := by
  have coeff (i : ι) (x : ℝ ⊗[ℤ] L) :
      ⟪e (c i), e x⟫_ℝ = c.repr x i := by
    calc
      _ = ⟪e (c i), e (∑ j, c.repr x j • c j)⟫_ℝ := by rw [c.sum_repr]
      _ = _ := by
        simp only [map_sum, map_smul, inner_sum, inner_smul_right,
          orthonormal_iff_ite.mp hc]
        simp
  let T := fun w : L →ₗ[ℤ] L =>
    algebraMap ℚ ℝ (LinearMap.trace ℚ _ (w.baseChange ℚ))
  have symm : T (u.comp g) = T (v.comp f) := by
    dsimp only [T]
    rw [(Q473.TraceExtend1312.trace_extend (u.comp g)).2.2,
      (Q473.TraceExtend1312.trace_extend (v.comp f)).2.2,
      LinearMap.baseChange_comp, LinearMap.baseChange_comp,
      LinearMap.trace_eq_matrix_trace ℝ c, LinearMap.trace_eq_matrix_trace ℝ c]
    unfold Matrix.trace
    apply Finset.sum_congr rfl
    intro j _
    simp only [Matrix.diag_apply, LinearMap.toMatrix_apply, LinearMap.comp_apply]
    rw [← coeff, ← coeff, hf, hg, real_inner_comm]
  refine ⟨?_, symm, (Q473.TraceExtend1312.trace_extend (u.comp g)).2.2.trans
    (Q473.TraceExtend1312.trace_extend (u.comp g)).2.1⟩
  have bc (a d : L →ₗ[ℤ] L) :
      (a + d).baseChange ℝ = a.baseChange ℝ + d.baseChange ℝ := by
    ext r x
    simp [TensorProduct.tmul_add]
  have plus : ∀ x y, ⟪e x, e ((u + v).baseChange ℝ y)⟫_ℝ =
      ⟪e ((f + g).baseChange ℝ x), e y⟫_ℝ := by
    intro x y
    simp only [bc, LinearMap.add_apply, map_add, inner_add_right, inner_add_left, hf, hg]
  have sqf := (Q473.HSRational1312.hs_rational b c e hc f u hf).1
  have sqg := (Q473.HSRational1312.hs_rational b c e hc g v hg).1
  have sq := (Q473.HSRational1312.hs_rational b c e hc (f + g) (u + v) plus).1
  have addT (a d : L →ₗ[ℤ] L) : T (a + d) = T a + T d := by
    dsimp only [T]
    rw [(Q473.TraceExtend1312.trace_extend (a + d)).2.2,
      (Q473.TraceExtend1312.trace_extend a).2.2,
      (Q473.TraceExtend1312.trace_extend d).2.2, bc, map_add]
  have expand (x y : ℝ) : (x + y)^2 = x^2 + y^2 + 2 * (x*y) := by ring
  change T ((u + v).comp (f + g)) = _ at sq
  simp only [LinearMap.add_comp, LinearMap.comp_add, addT, bc, map_add,
    Matrix.add_apply, expand, Finset.sum_add_distrib, ← Finset.mul_sum] at sq
  dsimp only [T] at symm sq
  linarith only [sqf, sqg, sq, symm]

end Q473.HSMixed1312
