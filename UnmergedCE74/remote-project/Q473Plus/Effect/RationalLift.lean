import Q473Plus.Effect.GeometricOutside
namespace Q473Plus.Effect.Payload
open CategoryTheory AlgebraicGeometry
variable {X : Scheme.{0}} {K L : Type} [Field K] [Field L] [Algebra K L]
    (π : X ⟶ Spec (CommRingCat.of K))

theorem lift_rational (x : Spec (CommRingCat.of K) ⟶ X) (hx : x ≫ π = 𝟙 _)
    (L : Type) [Field L] [Algebra K L] :
    let y := Spec.map (CommRingCat.ofHom (algebraMap K L)) ≫ x
    y ≫ π = Spec.map (CommRingCat.ofHom (algebraMap K L)) ∧
      y (IsLocalRing.closedPoint L) = x (IsLocalRing.closedPoint K) := by
  constructor
  · rw [Category.assoc,hx,Category.comp_id]
  · change x ((Spec.map (CommRingCat.ofHom (algebraMap K L))) (IsLocalRing.closedPoint L)) = _
    exact congrArg (fun z => x z) (Subsingleton.elim _ _)

theorem rational_definition (x : Spec (CommRingCat.of K) ⟶ X) (hx : x ≫ π = 𝟙 _)
    (L : Type) [Field L] [Algebra K L] :
    let y := Spec.map (CommRingCat.ofHom (algebraMap K L)) ≫ x
    Module.finrank K K ≤ 1 ∧
      (∃! z : Spec (CommRingCat.of L) ⟶ X, z ≫ 𝟙 X = y) ∧
      y (IsLocalRing.closedPoint L) = x (IsLocalRing.closedPoint K) := by
  exact ⟨by simp,⟨_,Category.comp_id _,fun z hz => (Category.comp_id z).symm.trans hz⟩,
    (lift_rational π x hx L).2⟩
end Q473Plus.Effect.Payload
