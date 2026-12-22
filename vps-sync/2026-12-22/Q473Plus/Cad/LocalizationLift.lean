import Mathlib
namespace Q473Plus.Cad
variable {R L : Type} [CommRing R] [Algebra ℚ R] [Field L] [Algebra ℚ L]

theorem localization_ext {f : R} (x y : Localization.Away f →ₐ[ℚ] L)
    (h : ∀ r : R, x (algebraMap R _ r) = y (algebraMap R _ r)) : x = y :=
  IsLocalization.algHom_ext (Submonoid.powers f) (AlgHom.ext h)

theorem localization_lift (y : R →ₐ[ℚ] L) (f : R) (hf : y f ≠ 0) :
    ∃! z : Localization.Away f →ₐ[ℚ] L, ∀ r : R, z (algebraMap R _ r) = y r := by
  let z : Localization.Away f →ₐ[ℚ] L := IsLocalization.Away.liftAlgHom f (isUnit_iff_ne_zero.mpr hf)
  have hz (r : R) : z (algebraMap R _ r) = y r :=
    IsLocalization.Away.lift_eq (S := Localization.Away f) (g := y.toRingHom)
      f (isUnit_iff_ne_zero.mpr hf) r
  exact ⟨z, hz, fun w hw => localization_ext w z (fun r => (hw r).trans (hz r).symm)⟩
end Q473Plus.Cad
