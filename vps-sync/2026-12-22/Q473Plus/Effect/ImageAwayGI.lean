import Q473Plus.Effect.AwayGI
namespace Q473Plus.Dominance
open CategoryTheory AlgebraicGeometry PrimeSpectrum
open scoped TensorProduct
variable {A B : Type} [CommRing A] [CommRing B] [Algebra A B]

set_option backward.isDefEq.respectTransparency false in
theorem imageOpenGI_of_tensor {X : Scheme.{0}} (e : X ≅ Spec (CommRingCat.of B))
    (q : X ⟶ Spec (CommRingCat.of A))
    (eq : q = e.hom ≫ Spec.map (CommRingCat.ofHom (algebraMap A B)))
    (a : A) (v : B)
    (h : ∀ (E : Type) [Field E] [Algebra A E], algebraMap A E a ≠ 0 →
      GeometricallyIntegral (Spec.map (CommRingCat.ofHom
        (algebraMap E (E ⊗[A] Localization.Away v))))) :
    GeometricallyIntegral (q.resLE (basicOpen a)
      ((e.hom ⁻¹ᵁ basicOpen v) ⊓ q ⁻¹ᵁ basicOpen a) inf_le_right) := by
  let W : (Spec (CommRingCat.of A)).Opens := basicOpen a
  let V : (Spec (CommRingCat.of B)).Opens := basicOpen v
  let U := e.hom ⁻¹ᵁ V
  let f := Spec.map (CommRingCat.ofHom (algebraMap A (Localization.Away v)))
  let t := (e.hom ∣_ V) ≫ (basicOpenIsoSpecAway (R := CommRingCat.of B) v).hom
  have sq : IsPullback t (U.ι ≫ q) f (𝟙 _) := by
    refine IsPullback.of_horiz_isIso ⟨?_⟩
    have he : CommRingCat.ofHom (algebraMap A (Localization.Away v)) =
        CommRingCat.ofHom (algebraMap A B) ≫
          CommRingCat.ofHom (algebraMap B (Localization.Away v)) :=
      CommRingCat.hom_ext (IsScalarTower.algebraMap_eq A B _)
    simp only [t, f, he, Spec.map_comp, Category.assoc, Category.comp_id, eq]
    rw [basicOpenIsoSpecAway_hom_SpecMap_assoc (R := CommRingCat.of B) v,
      morphismRestrict_ι_assoc]
  have pb := (isPullback_opens_inf U (q ⁻¹ᵁ W)).paste_vert
    (isPullback_morphismRestrict q W).flip
  rw [geometricallyIntegral_iff, geometrically_iff_forall_fiberToSpecResidueField]
  intro y
  apply (geometricallyIntegral_iff _).mp
  exact MorphismProperty.of_isPullback (P := @GeometricallyIntegral)
    (isPullback_fiberToSpecResidueField_of_isPullback (pb.paste_horiz sq) y)
    (fiberGI_of_tensor a h _ y.property)
#print axioms imageOpenGI_of_tensor
end Q473Plus.Dominance
