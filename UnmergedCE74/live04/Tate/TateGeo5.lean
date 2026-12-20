import IImageGalois

namespace Q473.ITateProd
open Q473.Variety

variable {K : Type} [Field K] (A : AbelianVariety K)

noncomputable def primaryThreeIntRep :
    Field.absoluteGaloisGroup K →* (geometricTate A 3 ≃ₗ[ℤ] geometricTate A 3) where
  toFun σ := (primaryGaloisRep A 3 σ).restrictScalars ℤ
  map_one' := by
    apply LinearEquiv.ext
    intro x
    change primaryGaloisRep A 3 1 x = x
    rw [map_one]
    rfl
  map_mul' σ τ := by
    apply LinearEquiv.ext
    intro x
    change primaryGaloisRep A 3 (σ * τ) x =
      primaryGaloisRep A 3 σ (primaryGaloisRep A 3 τ x)
    rw [map_mul]
    rfl

theorem primaryThreeIntRep_first (σ : Field.absoluteGaloisGroup K)
    (x : geometricTate A 3) :
    ((primaryThreeIntRep A σ x).val 1).val = σ • (x.val 1).val :=
  primaryGaloisRep_apply A 3 σ x 1

end Q473.ITateProd
