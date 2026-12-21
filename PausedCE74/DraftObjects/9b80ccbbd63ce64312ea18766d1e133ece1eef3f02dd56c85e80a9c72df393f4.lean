import Q473StrataReviewO
import Q473StrataReviewP

namespace Q473Plus.Effect.Payload.GeometricFamily.Ranked
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000

theorem genericPullbackPoint {X B : Scheme.{0}} [IsIntegral B] (p : X ⟶ B)
    (x : pullback p (B.fromSpecStalk (genericPoint B))) :
    p (pullback.fst p (B.fromSpecStalk (genericPoint B)) x) = genericPoint B := by
  let b : Spec (CommRingCat.of B.functionField) ⟶ B := B.fromSpecStalk (genericPoint B)
  change (pullback.fst p b ≫ p) x = genericPoint B
  rw [pullback.condition]
  change b (pullback.snd p b x) = genericPoint B
  rw [Subsingleton.elim (pullback.snd p b x) (IsLocalRing.closedPoint B.functionField)]
  exact Scheme.fromSpecStalk_closedPoint (x := genericPoint B)

theorem genericPullbackStalkBijective {X B : Scheme.{0}} [IsIntegral B] (p : X ⟶ B)
    (x : pullback p (B.fromSpecStalk (genericPoint B))) :
    Function.Bijective ((pullback.fst p (B.fromSpecStalk (genericPoint B))).stalkMap x).hom := by
  letI : Flat (B.fromSpecStalk (genericPoint B)) := flatGenericSpec B
  let f := pullback.fst p (B.fromSpecStalk (genericPoint B))
  exact ⟨flatStalkInjective f x, f.stalkMap_surjective x⟩

noncomputable def genericPullbackStalkEquiv {X B : Scheme.{0}} [IsIntegral B] (p : X ⟶ B)
    (x : pullback p (B.fromSpecStalk (genericPoint B))) :
    X.presheaf.stalk (pullback.fst p (B.fromSpecStalk (genericPoint B)) x) ≃+*
      (pullback p (B.fromSpecStalk (genericPoint B))).presheaf.stalk x :=
  RingEquiv.ofBijective _ (genericPullbackStalkBijective p x)

end Q473Plus.Effect.Payload.GeometricFamily.Ranked
