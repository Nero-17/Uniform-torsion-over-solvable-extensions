import Q473Plus.Effect.CommonOpenGI
namespace Q473Plus.Effect.Payload
open AlgebraicGeometry CategoryTheory
set_option maxHeartbeats 1000000
theorem affine_open_gi {E B C : Type} [Field E] [CommRing B] [CommRing C]
    [Algebra E B] [Algebra E C] [IsReduced B] (b : B) (c : C)
    [Nontrivial (Localization.Away b)]
    (e : Localization.Away c ≃ₐ[E] Localization.Away b)
    [GeometricallyIntegral (Spec.map (CommRingCat.ofHom (algebraMap E C)))]
    (r : ℕ) (dim : ∀ V ∈ irreducibleComponents (PrimeSpectrum B), r ≤ topologicalKrullDim ↥V)
    (drop : topologicalKrullDim ↥((PrimeSpectrum.basicOpen b : Set (PrimeSpectrum B))ᶜ) < r) :
    GeometricallyIntegral (Spec.map (CommRingCat.ofHom (algebraMap E B))) := by
  let i := Spec.map (CommRingCat.ofHom (algebraMap B (Localization.Away b)))
  let j := Spec.map (CommRingCat.ofHom (algebraMap C (Localization.Away c)))
  let h := Spec.map (CommRingCat.ofHom e.toRingEquiv.toRingHom)
  have : IsIso h := by
    let iso := e.toRingEquiv.toCommRingCatIso
    change IsIso (Spec.map iso.hom)
    infer_instance
  have eq : i ≫ Spec.map (CommRingCat.ofHom (algebraMap E B)) =
      (h ≫ j) ≫ Spec.map (CommRingCat.ofHom (algebraMap E C)) := by
    simp only [i,h,j,← Spec.map_comp]
    congr 1
    ext x
    exact (IsScalarTower.algebraMap_apply E B (Localization.Away b) x).symm.trans
      ((e.commutes x).symm.trans (congrArg e (IsScalarTower.algebraMap_apply E C (Localization.Away c) x)))
  apply common_open_integral i (h ≫ j) _ _ eq r dim
  change topologicalKrullDim ↥((Set.range (PrimeSpectrum.comap
    (algebraMap B (Localization.Away b))))ᶜ) < r
  rw [PrimeSpectrum.localization_away_comap_range (Localization.Away b) b]
  exact drop
#print axioms affine_open_gi
end Q473Plus.Effect.Payload
