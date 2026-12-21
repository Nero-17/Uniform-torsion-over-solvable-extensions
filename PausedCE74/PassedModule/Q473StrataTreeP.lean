import Q473StrataTreeO
import Q473StrataOpenP
import Q473StrataChevalleyP

namespace Q473Plus.Effect.Payload.GeometricFamily.Ranked
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
set_option backward.isDefEq.respectTransparency false

theorem smoothOverGenericOfPullback {X B : Scheme.{0}} [IsIntegral B]
    (p : X ⟶ B) [LocallyOfFinitePresentation p]
    (sm : ∀ y : ↥(pullback p (B.fromSpecStalk (genericPoint B))),
      y ∈ (pullback.snd p (B.fromSpecStalk (genericPoint B))).smoothLocus)
    (x : X) (hx : p x = genericPoint B) : x ∈ p.smoothLocus := by
  obtain ⟨y,rfl⟩ := genericPullbackLift p x hx
  exact smoothAtGenericPullbackImage p y (sm y)

theorem largestSmoothBaseOfPullback {X B : Scheme.{0}} [IsIntegral B]
    (p : X ⟶ B) [LocallyOfFinitePresentation p] [QuasiCompact p]
    [NoetherianSpace X] [CompactSpace B] [QuasiSeparatedSpace B]
    [Smooth (pullback.snd p (B.fromSpecStalk (genericPoint B)))] :
    ∃ V : Set B, IsOpen V ∧ genericPoint B ∈ V ∧ p ⁻¹' V ⊆ p.smoothLocus ∧
      ∀ W : Set B, IsOpen W → p ⁻¹' W ⊆ p.smoothLocus → W ⊆ V := by
  apply largestSmoothBaseGeneric p
  apply smoothOverGenericOfPullback
  intro y
  rw [Scheme.Hom.smoothLocus_eq_top]
  exact TopologicalSpace.Opens.mem_top y

end Q473Plus.Effect.Payload.GeometricFamily.Ranked

