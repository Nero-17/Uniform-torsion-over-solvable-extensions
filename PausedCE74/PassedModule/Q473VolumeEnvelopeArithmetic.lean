import Q473VolumeExactGapReal
namespace Q473Plus.Cad
theorem volume_lower_envelope_arithmetic
    (d dimG dimKer dimR dimA : ℕ)
    (scale : ℝ) (hs : 0 ≤ scale)
    (hG : dimG ≤ dimKer + dimR)
    (hA : d * dimKer ≤ dimA) :
    (d : ℝ) * (scale * (dimG : ℝ) - scale * (dimR : ℝ)) ≤
      scale * (dimA : ℝ) := by
  have hG' : (dimG : ℝ) ≤ (dimKer : ℝ) + (dimR : ℝ) := by exact_mod_cast hG
  have hA' : (d : ℝ) * (dimKer : ℝ) ≤ (dimA : ℝ) := by exact_mod_cast hA
  calc
    _ = scale * ((d : ℝ) * ((dimG : ℝ) - (dimR : ℝ))) := by ring
    _ ≤ scale * ((d : ℝ) * (dimKer : ℝ)) := by
      apply mul_le_mul_of_nonneg_left _ hs
      exact mul_le_mul_of_nonneg_left
        (sub_le_iff_le_add.mpr hG') (Nat.cast_nonneg d)
    _ ≤ _ := mul_le_mul_of_nonneg_left hA' hs
#print axioms volume_lower_envelope_arithmetic
end Q473Plus.Cad
