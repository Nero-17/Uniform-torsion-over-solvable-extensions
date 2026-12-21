import Mathlib

open Matrix
namespace Q473Plus.Audit04

/- CE74 1365–1392, in the two equal homology blocks of X⁴.
   Z is arbitrary: skew-adjointness is needed only for Gram integrality. -/
theorem homology_transform_det {ι : Type*} [Fintype ι] [DecidableEq ι]
    (a c p : ℚ) (hp : p ≠ 0) (Z : Matrix ι ι ℚ) :
    (fromBlocks (1 : Matrix ι ι ℚ) (c • (1 : Matrix ι ι ℚ))
      (a • (1 : Matrix ι ι ℚ)) ((1 + a*c) • (1 : Matrix ι ι ℚ)) *
      fromBlocks 1 0 Z 1 *
      fromBlocks (p⁻¹ • (1 : Matrix ι ι ℚ)) 0 0 (p • (1 : Matrix ι ι ℚ))).det = 1 := by
  have first :
      fromBlocks (1 : Matrix ι ι ℚ) (c • (1 : Matrix ι ι ℚ))
        (a • (1 : Matrix ι ι ℚ)) ((1 + a*c) • (1 : Matrix ι ι ℚ)) =
      fromBlocks (1 : Matrix ι ι ℚ) 0 (a • (1 : Matrix ι ι ℚ)) 1 *
        fromBlocks (1 : Matrix ι ι ℚ) (c • (1 : Matrix ι ι ℚ)) 0 1 := by
    rw [fromBlocks_multiply]
    simp [Matrix.smul_mul, Matrix.mul_smul, smul_smul, add_smul, add_comm]
  rw [first, Matrix.det_mul, Matrix.det_mul, Matrix.det_mul,
    Matrix.det_fromBlocks_zero₁₂, Matrix.det_fromBlocks_zero₂₁,
    Matrix.det_fromBlocks_zero₁₂, Matrix.det_fromBlocks_zero₁₂]
  simp [Matrix.det_smul, hp]

end Q473Plus.Audit04
