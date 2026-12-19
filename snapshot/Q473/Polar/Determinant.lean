import Mathlib

/-! The real homology calculation in §3.2, in an orthonormal basis. Each
block may have any finite size, including zero. -/

namespace Q473.Polar

open Matrix

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

noncomputable def realPolarMix (ι : Type*) [DecidableEq ι] (a c : ℝ) :
    Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ :=
  fromBlocks (1 : Matrix ι ι ℝ) (c • (1 : Matrix ι ι ℝ))
    (a • (1 : Matrix ι ι ℝ)) ((1 + a * c) • (1 : Matrix ι ι ℝ))

/-- The scalar factor is a product of two integral shears when a and c are integers. -/
theorem realPolarMix_eq (a c : ℝ) :
    realPolarMix ι a c =
      fromBlocks (1 : Matrix ι ι ℝ) 0 (a • (1 : Matrix ι ι ℝ)) 1 *
      fromBlocks (1 : Matrix ι ι ℝ) (c • (1 : Matrix ι ι ℝ)) 0 1 := by
  rw [fromBlocks_multiply]
  simp only [realPolarMix, zero_mul, mul_zero, zero_add, add_zero, one_mul, mul_one,
    smul_mul_assoc, smul_smul, add_smul, one_smul,
    add_comm ((a * c) • (1 : Matrix ι ι ℝ)) 1]

noncomputable def realPolarMatrix (p a c : ℝ) (Z : Matrix ι ι ℝ) :
    Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ :=
  realPolarMix ι a c * fromBlocks 1 0 Z 1 *
    fromBlocks (p⁻¹ • (1 : Matrix ι ι ℝ)) 0 0 (p • (1 : Matrix ι ι ℝ))

/-- Neither skew-adjointness nor the two congruences enter the determinant. -/
theorem realPolarMatrix_det {p : ℝ} (hp : p ≠ 0) (a c : ℝ) (Z : Matrix ι ι ℝ) :
    (realPolarMatrix p a c Z).det = 1 := by
  simp only [realPolarMatrix, realPolarMix_eq, det_mul, det_fromBlocks_zero₁₂,
    det_fromBlocks_zero₂₁, det_smul, det_one, one_mul, mul_one]
  rw [← mul_pow, inv_mul_cancel₀ hp, one_pow]

theorem realPolarGram_det {p : ℝ} (hp : p ≠ 0) (a c : ℝ) (Z : Matrix ι ι ℝ) :
    ((realPolarMatrix p a c Z)ᵀ * realPolarMatrix p a c Z).det = 1 := by
  rw [det_mul, det_transpose, realPolarMatrix_det hp, one_mul]

theorem realPolarGram_posDef {p : ℝ} (hp : p ≠ 0) (a c : ℝ) (Z : Matrix ι ι ℝ) :
    ((realPolarMatrix p a c Z)ᵀ * realPolarMatrix p a c Z).PosDef := by
  have h : ((realPolarMatrix p a c Z)ᵀ * realPolarMatrix p a c Z).PosSemidef := by
    simpa only [conjTranspose_eq_transpose_of_trivial] using
      posSemidef_conjTranspose_mul_self (realPolarMatrix p a c Z)
  exact h.posDef_iff_det_ne_zero.mpr (by rw [realPolarGram_det hp]; exact one_ne_zero)

end Q473.Polar
