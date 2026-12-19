import Mathlib

/-! The real matrix realization with Hilbert–Schmidt norm, in column order. -/

namespace Q473.PolarBridge

open scoped Matrix

variable {A ι : Type*} [NormedRing A] [Fintype ι] [DecidableEq ι]

noncomputable def hilbertMap (ρ : A →+* Matrix ι ι ℝ) :
    A →+ EuclideanSpace ℝ (ι × ι) where
  toFun v := WithLp.toLp 2 (fun p : ι × ι => ρ v p.2 p.1)
  map_zero' := by
    apply PiLp.ext
    intro p
    change ρ 0 p.2 p.1 = 0
    rw [map_zero, Matrix.zero_apply]
  map_add' v w := by
    apply PiLp.ext
    intro p
    change ρ (v + w) p.2 p.1 = ρ v p.2 p.1 + ρ w p.2 p.1
    rw [map_add, Matrix.add_apply]

theorem hilbertMap_norm_sq (ρ : A →+* Matrix ι ι ℝ) (v : A) :
    ‖hilbertMap ρ v‖ ^ 2 = Matrix.trace ((ρ v)ᵀ * ρ v) := by
  rw [PiLp.norm_sq_eq_of_L2, Fintype.sum_prod_type]
  change (∑ i, ∑ k, ‖ρ v k i‖ ^ 2) = ∑ i, ((ρ v)ᵀ * ρ v) i i
  simp only [Real.norm_eq_abs, sq_abs]
  simp only [pow_two, Matrix.mul_apply, Matrix.transpose_apply]

theorem exists_hilbert_map (ρ : A →+* Matrix ι ι ℝ)
    (hn : ∀ v, Matrix.trace ((ρ v)ᵀ * ρ v) = ‖v‖ ^ 2) :
    ∃ j : A →+ EuclideanSpace ℝ (ι × ι), ∀ v, ‖j v‖ = ‖v‖ := by
  refine ⟨hilbertMap ρ, fun v => ?_⟩
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    ((hilbertMap_norm_sq ρ v).trans (hn v))

end Q473.PolarBridge
