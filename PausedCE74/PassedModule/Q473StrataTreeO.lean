import Q473StrataTreeN
import Q473StrataReviewP
import Mathlib.AlgebraicGeometry.PullbackCarrier

namespace Q473Plus.Effect.Payload.GeometricFamily.Ranked
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000

theorem genericPullbackLift {X B : Scheme.{0}} [IsIntegral B] (p : X ⟶ B)
    (x : X) (hx : p x = genericPoint B) :
    ∃ y : ↥(pullback p (B.fromSpecStalk (genericPoint B))),
      pullback.fst p (B.fromSpecStalk (genericPoint B)) y = x := by
  let z : Spec (B.presheaf.stalk (genericPoint B)) := IsLocalRing.closedPoint B.functionField
  obtain ⟨y,hy,_⟩ := Scheme.exists_preimage_of_isPullback
    (IsPullback.of_hasPullback p (B.fromSpecStalk (genericPoint B))) x z
    (hx.trans (genericSpecImage B z).symm)
  exact ⟨y,hy⟩

theorem genericPullbackRange {X B : Scheme.{0}} [IsIntegral B] (p : X ⟶ B) :
    Set.range (pullback.fst p (B.fromSpecStalk (genericPoint B))) =
      p ⁻¹' {genericPoint B} := by
  ext x
  constructor
  · rintro ⟨y,rfl⟩
    exact genericPullbackPoint p y
  · exact genericPullbackLift p x

theorem genericPullbackLiftWithStalk {X B : Scheme.{0}} [IsIntegral B] (p : X ⟶ B)
    (x : X) (hx : p x = genericPoint B) :
    ∃ y : ↥(pullback p (B.fromSpecStalk (genericPoint B))),
      pullback.fst p (B.fromSpecStalk (genericPoint B)) y = x ∧
      Nonempty (X.presheaf.stalk x ≃+*
        (pullback p (B.fromSpecStalk (genericPoint B))).presheaf.stalk y) := by
  obtain ⟨y,rfl⟩ := genericPullbackLift p x hx
  exact ⟨y,rfl,⟨genericPullbackStalkEquiv p y⟩⟩

end Q473Plus.Effect.Payload.GeometricFamily.Ranked

