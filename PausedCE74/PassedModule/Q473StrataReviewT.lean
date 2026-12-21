import Q473StrataReviewS
namespace Q473Plus.Effect.Payload.GeometricFamily.Ranked
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
set_option backward.isDefEq.respectTransparency false

theorem retainedSmoothComponent {X B : Scheme.{0}} [IsIntegral B]
    (p : X ⟶ B) [LocallyOfFinitePresentation p] (W : X.Opens)
    (C other : Set ↥(pullback p (B.fromSpecStalk (genericPoint B))))
    (irr : IsIrreducible C)
    (hit : ∃ x ∈ C, pullback.fst p (B.fromSpecStalk (genericPoint B)) x ∈ W)
    (avoid : ∀ x : ↥(pullback p (B.fromSpecStalk (genericPoint B))),
      pullback.fst p (B.fromSpecStalk (genericPoint B)) x ∈ W → x ∉ other)
    (h : ∀ x : ↥(pullback p (B.fromSpecStalk (genericPoint B))),
      pullback.fst p (B.fromSpecStalk (genericPoint B)) x ∈ W →
      x ∈ (pullback.snd p (B.fromSpecStalk (genericPoint B))).smoothLocus) :
    ∃ V : X.Opens, V ≤ W ∧ Smooth (V.ι ≫ p) ∧
      (∀ x : ↥(pullback p (B.fromSpecStalk (genericPoint B))),
        pullback.fst p (B.fromSpecStalk (genericPoint B)) x ∈ V → x ∉ other) ∧
      C ⊆ closure (C ∩ (pullback.fst p (B.fromSpecStalk (genericPoint B))) ⁻¹' (V : Set X)) := by
  obtain ⟨V, sub, sm, same⟩ := retainedSmoothSpread p W h
  refine ⟨V, sub, sm, fun x hx => avoid x ((same x).mp hx), ?_⟩
  obtain ⟨x, hx, hw⟩ := hit
  intro y hy
  apply mem_closure_iff.mpr
  intro U hu hU
  obtain ⟨z, hz, hzu, hzv⟩ := irr.isPreirreducible U _
    hu (V.isOpen.preimage (pullback.fst p (B.fromSpecStalk (genericPoint B))).continuous)
    ⟨y, hy, hU⟩ ⟨x, hx, (same x).mpr hw⟩
  exact ⟨z, hzu, hz, hzv⟩

#print axioms retainedSmoothComponent
end Q473Plus.Effect.Payload.GeometricFamily.Ranked
