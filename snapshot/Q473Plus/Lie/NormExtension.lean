import Mathlib
namespace Q473Plus.Lie.Grid.Model
variable {p : ℕ} [Fact p.Prime] (L : Type*) [fld : Field L] [alg : Algebra ℚ_[p] L]
    [FiniteDimensional ℚ_[p] L]

noncomputable section
variable (p) in
theorem padic_extension_ultrametric :
    let _ : NormedField L := spectralNorm.normedField ℚ_[p] L
    IsUltrametricDist L := by
  let _ : NormedField L := spectralNorm.normedField ℚ_[p] L
  constructor
  intro x y z
  rw [dist_eq_norm_sub,dist_eq_norm_sub,dist_eq_norm_sub]
  have h : ‖(x-y)+(y-z)‖ ≤ max ‖x-y‖ ‖y-z‖ :=
    isNonarchimedean_spectralNorm (K := ℚ_[p]) (x-y) (y-z)
  simpa only [sub_add_sub_cancel] using h

variable (p) in
theorem padic_extension_compatible :
    let N : NormedField L := spectralNorm.normedField ℚ_[p] L
    let U : NormedAlgebra ℚ_[p] L := spectralNorm.normedAlgebra ℚ_[p] L
    N.toField = fld ∧
      U.toAlgebra = alg ∧ IsUltrametricDist L ∧ CompleteSpace L := by
  exact ⟨rfl,rfl,padic_extension_ultrametric p L, spectralNorm.completeSpace ℚ_[p] L⟩
end
end Q473Plus.Lie.Grid.Model
