import Q473StrataTreeP

namespace Q473Plus.Effect.Payload.GeometricFamily.Ranked
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
set_option backward.isDefEq.respectTransparency false

theorem genericImageStalkSmooth90 {X B : Scheme.{0}} [IsIntegral B]
    (p : X ⟶ B) [LocallyOfFinitePresentation p]
    (x : ↥(pullback p (B.fromSpecStalk (genericPoint B))))
    (h : ((pullback.snd p (B.fromSpecStalk (genericPoint B))).stalkMap x).hom.FormallySmooth) :
    let y := pullback.fst p (B.fromSpecStalk (genericPoint B)) x
    p y = genericPoint B ∧ y ∈ p.smoothLocus ∧
      Nonempty (X.presheaf.stalk y ≃+*
        (pullback p (B.fromSpecStalk (genericPoint B))).presheaf.stalk x) :=
  ⟨genericPullbackPoint p x, smoothAtGenericPullbackImage p x
    (Scheme.Hom.mem_smoothLocus.mpr h), ⟨genericPullbackStalkEquiv p x⟩⟩

theorem genericSmoothStalkLift90 {X B : Scheme.{0}} [IsIntegral B]
    (p : X ⟶ B) [LocallyOfFinitePresentation p]
    [Smooth (pullback.snd p (B.fromSpecStalk (genericPoint B)))]
    (y : X) (hy : p y = genericPoint B) :
    y ∈ p.smoothLocus ∧ ∃ x : ↥(pullback p (B.fromSpecStalk (genericPoint B))),
      pullback.fst p (B.fromSpecStalk (genericPoint B)) x = y ∧
      Nonempty (X.presheaf.stalk y ≃+*
        (pullback p (B.fromSpecStalk (genericPoint B))).presheaf.stalk x) := by
  refine ⟨smoothOverGenericOfPullback p ?_ y hy,genericPullbackLiftWithStalk p y hy⟩
  intro x
  rw [Scheme.Hom.smoothLocus_eq_top]
  exact TopologicalSpace.Opens.mem_top x

#print axioms genericImageStalkSmooth90
#print axioms genericSmoothStalkLift90
end Q473Plus.Effect.Payload.GeometricFamily.Ranked
