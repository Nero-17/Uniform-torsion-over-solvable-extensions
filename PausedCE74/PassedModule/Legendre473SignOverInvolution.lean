import Legendre473SignOver

noncomputable section
namespace Q473.Legendre473
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

def signSchemeIso : legendreScheme ≅ legendreScheme where
  hom := signScheme
  inv := signScheme
  hom_inv_id := signScheme_sq
  inv_hom_id := signScheme_sq

def signOverIso : fieldTarget ≅ fieldTarget where
  hom := signOver
  inv := signOver
  hom_inv_id := signOver_sq
  inv_hom_id := signOver_sq

theorem signSchemeIso_chart (b : Bool) :
    legendreIn b ≫ signSchemeIso.hom = signSpec b ≫ legendreIn b :=
  signScheme_chart b

theorem signOverIso_underlying :
    signOverIso.hom.left = signSchemeIso.hom := rfl

variable {T U : Over (Spec (.of ℚ))}

theorem signOver_point_sq (p : T ⟶ fieldTarget) :
    (p ≫ signOver) ≫ signOver = p := by
  rw [Category.assoc, signOver_sq, Category.comp_id]

def signOverPointPerm (T : Over (Spec (.of ℚ))) : Equiv.Perm (T ⟶ fieldTarget) where
  toFun p := p ≫ signOver
  invFun p := p ≫ signOver
  left_inv := signOver_point_sq
  right_inv := signOver_point_sq

theorem signOverPointPerm_natural (u : U ⟶ T) (p : T ⟶ fieldTarget) :
    signOverPointPerm U (u ≫ p) = u ≫ signOverPointPerm T p :=
  Category.assoc u p signOver

theorem signOverPointPerm_eq_iff (p q : T ⟶ fieldTarget) :
    signOverPointPerm T p = q ↔ p = signOverPointPerm T q := by
  change p ≫ signOver = q ↔ p = q ≫ signOver
  constructor
  · rintro rfl
    exact (signOver_point_sq p).symm
  · rintro rfl
    exact signOver_point_sq q

end Q473.Legendre473