import Mathlib

namespace Q473.Legendre473
open MvPolynomial HomogeneousLocalization
attribute [local instance] MvPolynomial.gradedAlgebra

local notation "G" => homogeneousSubmodule (Fin 2) ℚ
local notation "U" => (X (0 : Fin 2) : MvPolynomial (Fin 2) ℚ)
local notation "V" => (X (1 : Fin 2) : MvPolynomial (Fin 2) ℚ)

private theorem properFraction_deg (i : Fin 2) : X i ∈ G 1 :=
  isHomogeneous_X _ _

theorem properFraction_mul :
    awayMap (f := U) G (properFraction_deg 1) (show U * V = U * V from rfl)
      (Away.mk G (properFraction_deg 0) 1 V (by simpa using properFraction_deg 1)) *
    awayMap (f := V) G (properFraction_deg 0) (mul_comm U V)
      (Away.mk G (properFraction_deg 1) 1 U (by simpa using properFraction_deg 0)) = 1 := by
  rw [ext_iff_val]
  simp only [val_mul, val_one, awayMap_mk, Away.val_mk, Localization.mk_mul]
  rw [← Localization.mk_one, Localization.mk_eq_mk_iff, Localization.r_iff_exists]
  refine ⟨1, ?_⟩
  simp only [OneMemClass.coe_one, one_mul, Submonoid.coe_mul, mul_one, pow_one]
  ring

end Q473.Legendre473


