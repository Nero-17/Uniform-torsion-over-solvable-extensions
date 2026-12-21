import Q473StrataReviewN

open AlgebraicGeometry CategoryTheory

namespace Q473Plus.Effect.Payload.GeometricFamily.Ranked

theorem genericSpecImage (B : Scheme.{0}) [IsIntegral B]
    (x : Spec (B.presheaf.stalk (genericPoint B))) :
    B.fromSpecStalk (genericPoint B) x = genericPoint B := by
  have h : B.fromSpecStalk (genericPoint B) x ∈
      Set.range (B.fromSpecStalk (genericPoint B)) := ⟨x, rfl⟩
  rw [Scheme.range_fromSpecStalk] at h
  exact (Specializes.antisymm h (genericPoint_specializes _)).eq

theorem flatGenericSpec (B : Scheme.{0}) [IsIntegral B] :
    Flat (B.fromSpecStalk (genericPoint B)) := by
  apply (Flat.iff_flat_stalkMap _).mpr
  intro x
  exact flatStalkOverGeneric _ x (genericSpecImage B x)

#print axioms flatGenericSpec

end Q473Plus.Effect.Payload.GeometricFamily.Ranked
