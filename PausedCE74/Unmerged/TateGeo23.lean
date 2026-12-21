import TateGeo8
import IImageGalois

namespace Q473Plus
open Q473.Main Q473.Fields Q473.PrimeBridge Q473.ModelBridge Q473.Variety
open Q473.ITateProd Matrix

variable {p g d : ℕ} [Fact p.Prime]

/-- The coordinates on all four pairs use the same original and dual bases.
The fibre projections only need to intertwine one coordinate at a time. -/
theorem zarhinFiberIntertwiner23 (analytic : GeometricUniformisation)
    (i : Member g d) (B F : AbelianVariety i.K)
    (dual : Gal i.K →* Matrix.GeneralLinearGroup (Fin (2*g)) ℤ_[p])
    (a : (Fin (2*g) → ℤ_[p]) ≃ₗ[ℤ_[p]] geometricTate i.variety p)
    (b : (Fin (2*g) → ℤ_[p]) ≃ₗ[ℤ_[p]] geometricTate B p)
    (split : geometricTate F p ≃ₗ[ℤ_[p]]
      (Fin 4 → geometricTate i.variety p × geometricTate B p))
    (ha : ∀ s x, a ((tateRep analytic p i s).val *ᵥ x) =
      primaryGaloisRep i.variety p s (a x))
    (hb : ∀ s x, b ((dual s).val *ᵥ x) = primaryGaloisRep B p s (b x))
    (left : ∀ s y j, (split (primaryGaloisRep F p s y) j).1 =
      primaryGaloisRep i.variety p s (split y j).1)
    (right : ∀ s y j, (split (primaryGaloisRep F p s y) j).2 =
      primaryGaloisRep B p s (split y j).2) :
    ∃ w : (FourPairs (Fin (2*g)) → ℤ_[p]) ≃ₗ[ℤ_[p]] geometricTate F p,
      (∀ x j, split (w x) j =
        (a (fourCoordinates8 x j).1, b (fourCoordinates8 x j).2)) ∧
      ∀ s x, w ((zarhinRep analytic i dual s).val *ᵥ x) =
        primaryGaloisRep F p s (w x) := by
  let pairs : (Fin 4 → (Fin (2*g) → ℤ_[p]) × (Fin (2*g) → ℤ_[p])) ≃ₗ[ℤ_[p]]
      (Fin 4 → geometricTate i.variety p × geometricTate B p) :=
    LinearEquiv.piCongrRight (fun _ => a.prodCongr b)
  let w := (fourCoordinates8.trans pairs).trans split.symm
  have coord (x : FourPairs (Fin (2*g)) → ℤ_[p]) (j : Fin 4) :
      split (w x) j = (a (fourCoordinates8 x j).1, b (fourCoordinates8 x j).2) := by
    change split (split.symm (pairs (fourCoordinates8 x))) j = _
    rw [split.apply_symm_apply]
    rfl
  refine ⟨w, coord, ?_⟩
  intro s x
  apply split.injective
  funext j
  apply Prod.ext
  · rw [left, coord, coord, zarhin_four_equivariant8]
    exact ha s _
  · rw [right, coord, coord, zarhin_four_equivariant8]
    exact hb s _

end Q473Plus
