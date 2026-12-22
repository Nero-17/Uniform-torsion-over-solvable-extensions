import AtlasSourceGenericGI
namespace Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
theorem sourceGenericPoint {U Y B : Scheme.{0}} [IsIntegral Y] [IsIntegral B]
    (i : U ⟶ Y) [IsDominant i] [QuasiCompact i]
    (p : Y ⟶ B) [GeometricallyIntegral (i ≫ p)] :
    GeometricallyIntegral (pullback.snd p (B.fromSpecStalk (genericPoint B))) := by
  let b : Spec (CommRingCat.of B.functionField) ⟶ B := B.fromSpecStalk (genericPoint B)
  have fb : Flat b := by
    apply Flat.of_stalkMap
    intro x
    have e : b x = genericPoint B := by
      rw [Subsingleton.elim x (IsLocalRing.closedPoint B.functionField)]
      exact Scheme.fromSpecStalk_closedPoint (x := genericPoint B)
    have fld : IsField (B.presheaf.stalk (b x)) := by
      rw [e]
      exact Field.toIsField B.functionField
    let := fld.toField
    algebraize [(b.stalkMap x).hom]
    change Module.Flat (B.presheaf.stalk (b x)) ((Spec (CommRingCat.of B.functionField)).presheaf.stalk x)
    infer_instance
  exact sourceGenericGI i p b
#print axioms sourceGenericPoint
end Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags
