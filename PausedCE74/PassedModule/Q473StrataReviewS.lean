import Q473StrataOpenP
namespace Q473Plus.Effect.Payload.GeometricFamily.Ranked
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
set_option backward.isDefEq.respectTransparency false

theorem retainedSmoothSpread {X B : Scheme.{0}} [IsIntegral B]
    (p : X ⟶ B) [LocallyOfFinitePresentation p] (W : X.Opens)
    (h : ∀ x : ↥(pullback p (B.fromSpecStalk (genericPoint B))),
      pullback.fst p (B.fromSpecStalk (genericPoint B)) x ∈ W →
      x ∈ (pullback.snd p (B.fromSpecStalk (genericPoint B))).smoothLocus) :
    ∃ V : X.Opens, V ≤ W ∧ Smooth (V.ι ≫ p) ∧
      ∀ x : ↥(pullback p (B.fromSpecStalk (genericPoint B))),
        pullback.fst p (B.fromSpecStalk (genericPoint B)) x ∈ V ↔
        pullback.fst p (B.fromSpecStalk (genericPoint B)) x ∈ W := by
  refine ⟨W ⊓ p.smoothLocus, inf_le_left, ?_, ?_⟩
  · apply Scheme.Hom.smoothLocus_eq_top_iff.mp
    rw [← Scheme.Hom.preimage_smoothLocus_eq]
    apply top_unique
    intro x _
    exact x.property.2
  · intro x
    exact ⟨fun hx => hx.1, fun hx => ⟨hx, smoothAtGenericPullbackImage p x (h x hx)⟩⟩

#print axioms retainedSmoothSpread
end Q473Plus.Effect.Payload.GeometricFamily.Ranked
