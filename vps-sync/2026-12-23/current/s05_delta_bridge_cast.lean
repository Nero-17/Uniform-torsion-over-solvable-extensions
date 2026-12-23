import Mathlib

namespace Q473.CE74.DeltaBridgeCast

open scoped Matrix RealInnerProductSpace

theorem gram_det_cast {ι E : Type*} [Fintype ι] [DecidableEq ι]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (D S C : Matrix ι ι ℤ) (v : ι → E)
    (pairing : ∀ i j, ⟪v i, v j⟫ =
      ((∑ k, ∑ l, C k i * D k l * (S * C) l j : ℤ) : ℝ)) :
    |(Matrix.gram ℝ v).det| = ((|(Cᵀ * D * (S * C)).det| : ℤ) : ℝ) := by
  let M := Cᵀ * D * (S * C)
  have entry (i j : ι) : M i j = ∑ k, ∑ l, C k i * D k l * (S * C) l j := by
    change (Cᵀ * D * (S * C)) i j = _
    rw [Matrix.mul_apply]
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul]
    rw [Finset.sum_comm]
  have gram : Matrix.gram ℝ v = (Int.castRingHom ℝ).mapMatrix M := by
    ext i j
    change ⟪v i, v j⟫ = ((M i j : ℤ) : ℝ)
    rw [pairing, entry]
  rw [gram, Int.cast_abs]
  exact congrArg (fun x : ℝ => |x|) ((Int.castRingHom ℝ).map_det M).symm

end Q473.CE74.DeltaBridgeCast
