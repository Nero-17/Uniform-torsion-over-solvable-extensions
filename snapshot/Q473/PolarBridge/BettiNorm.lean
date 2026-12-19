import Mathlib

namespace Q473.PolarBridge

open Matrix
open scoped Matrix.Norms.Frobenius

variable {A : Type*} [rA : Ring A] {N : ℕ}

/-- Pull the Frobenius norm back along the faithful real representation. -/
noncomputable abbrev bettiNormedRing (ρ : A →+* Matrix (Fin N) (Fin N) ℝ)
    (hρ : Function.Injective ρ) : NormedRing A :=
  NormedRing.induced A (Matrix (Fin N) (Fin N) ℝ) ρ hρ

theorem bettiNormedRing_toRing (ρ : A →+* Matrix (Fin N) (Fin N) ℝ)
    (hρ : Function.Injective ρ) : (bettiNormedRing ρ hρ).toRing = rA := rfl

theorem betti_matrix_trace_norm (M : Matrix (Fin N) (Fin N) ℝ) :
    trace (Mᵀ * M) = ‖M‖ ^ 2 := by
  have h : 0 ≤ ∑ i, ∑ j, ‖M i j‖ ^ (2 : ℝ) := by positivity
  rw [Matrix.frobenius_norm_def, ← Real.sqrt_eq_rpow, Real.sq_sqrt h]
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply,
    Real.rpow_two, Real.norm_eq_abs, sq_abs]
  rw [Finset.sum_comm]
  simp only [pow_two]

/-- The norm identity required by the polarized product, with no extra norm hypothesis. -/
theorem betti_trace_norm (ρ : A →+* Matrix (Fin N) (Fin N) ℝ)
    (hρ : Function.Injective ρ) :
    letI := bettiNormedRing ρ hρ
    ∀ v : A, trace ((ρ v)ᵀ * ρ v) = ‖v‖ ^ 2 :=
  fun v => betti_matrix_trace_norm (ρ v)

end Q473.PolarBridge
