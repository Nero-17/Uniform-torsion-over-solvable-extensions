import Q473Plus.Effect.AwayGI
namespace Q473Plus.Dominance
open CategoryTheory AlgebraicGeometry PrimeSpectrum
open scoped TensorProduct
variable {A B : Type} [CommRing A] [CommRing B] [Algebra A B]

set_option backward.isDefEq.respectTransparency false in
theorem sourceOpenGI_of_tensor (a : A) (v : B)
    (h : ∀ (E : Type) [Field E] [Algebra A E], algebraMap A E a ≠ 0 →
      GeometricallyIntegral (Spec.map (CommRingCat.ofHom
        (algebraMap E (E ⊗[A] Localization.Away v))))) :
    GeometricallyIntegral ((Scheme.Opens.ι (X := Spec (CommRingCat.of B)) (basicOpen v) ≫
      Spec.map (CommRingCat.ofHom (algebraMap A B))) ∣_
      (basicOpen a : (Spec (CommRingCat.of A)).Opens)) := by
  let U : (Spec (CommRingCat.of A)).Opens := basicOpen a
  let g := Scheme.Opens.ι (X := Spec (CommRingCat.of B)) (basicOpen v) ≫
    Spec.map (CommRingCat.ofHom (algebraMap A B))
  let f := Spec.map (CommRingCat.ofHom (algebraMap A (Localization.Away v)))
  have sq : IsPullback (basicOpenIsoSpecAway (R := CommRingCat.of B) v).hom g f (𝟙 _) := by
    refine IsPullback.of_horiz_isIso ⟨?_⟩
    have he : CommRingCat.ofHom (algebraMap A (Localization.Away v)) =
        CommRingCat.ofHom (algebraMap A B) ≫
          CommRingCat.ofHom (algebraMap B (Localization.Away v)) :=
      CommRingCat.hom_ext (IsScalarTower.algebraMap_eq A B _)
    simp only [f, g, he, Spec.map_comp,
      Category.comp_id]
    exact basicOpenIsoSpecAway_hom_SpecMap_assoc (R := CommRingCat.of B) v (Spec.map (CommRingCat.ofHom (algebraMap A B)))
  rw [geometricallyIntegral_iff, geometrically_iff_forall_fiberToSpecResidueField]
  intro y
  apply (geometricallyIntegral_iff _).mp
  exact MorphismProperty.of_isPullback (P := @GeometricallyIntegral)
    (isPullback_fiberToSpecResidueField_of_isPullback
      ((isPullback_morphismRestrict g U).flip.paste_horiz sq) y)
    (fiberGI_of_tensor a h _ y.property)
#print axioms sourceOpenGI_of_tensor
end Q473Plus.Dominance
