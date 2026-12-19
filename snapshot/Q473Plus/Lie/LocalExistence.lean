import Q473Plus.Lie.LocalBasis
import Q473Plus.Lie.UnitBallIntegral
import Q473Plus.Lie.NormExtension
namespace Q473Plus.Lie.Grid.Model
theorem local_existence (p : ℕ) [Fact p.Prime] (L : Type) [Field L] [Algebra ℚ_[p] L]
    [FiniteDimensional ℚ_[p] L] : Nonempty (LocalIntegers p L) := by
  let _ : NormedField L := spectralNorm.normedField ℚ_[p] L
  let _ : NormedAlgebra ℚ_[p] L := spectralNorm.normedAlgebra ℚ_[p] L
  let _ : IsUltrametricDist L := padic_extension_ultrametric p L
  let _ : Algebra ℤ_[p] L := ((algebraMap ℚ_[p] L).comp (algebraMap ℤ_[p] ℚ_[p])).toAlgebra
  let _ : IsScalarTower ℤ_[p] ℚ_[p] L := IsScalarTower.of_algebraMap_eq fun _ => rfl
  apply local_basis
  intro x
  rcases le_total ‖x‖ 1 with h | h
  · exact Or.inl (unit_ball_integral x h)
  · exact Or.inr (unit_ball_integral x⁻¹ (by rw [norm_inv]; exact inv_le_one_of_one_le₀ h))
end Q473Plus.Lie.Grid.Model
