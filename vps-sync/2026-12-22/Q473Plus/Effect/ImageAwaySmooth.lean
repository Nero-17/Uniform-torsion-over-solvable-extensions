import Mathlib
namespace Q473Plus.Dominance
open CategoryTheory AlgebraicGeometry PrimeSpectrum
open scoped TensorProduct
variable {A B : Type} [CommRing A] [CommRing B] [Algebra A B]

set_option backward.isDefEq.respectTransparency false in
theorem imageOpenSmooth_of_standard {X : Scheme.{0}} (e : X ≅ Spec (CommRingCat.of B))
    (q : X ⟶ Spec (CommRingCat.of A))
    (eq : q = e.hom ≫ Spec.map (CommRingCat.ofHom (algebraMap A B)))
    (a : A) (v : B)
    (n : ℕ) (h : Algebra.IsStandardSmoothOfRelativeDimension n A (Localization.Away v)) :
    SmoothOfRelativeDimension n (q.resLE (basicOpen a)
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
  apply MorphismProperty.of_isPullback (P := @SmoothOfRelativeDimension n) (pb.paste_horiz sq)
  rw [HasRingHomProperty.Spec_iff (P := @SmoothOfRelativeDimension n)]
  apply RingHom.locally_of RingHom.isStandardSmoothOfRelativeDimension_respectsIso
  exact (RingHom.isStandardSmoothOfRelativeDimension_algebraMap _).mpr h
#print axioms imageOpenSmooth_of_standard
end Q473Plus.Dominance
