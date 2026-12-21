import Q473StrataReviewT
import Q473StrataReviewU
namespace Q473Plus.Effect.Payload.GeometricFamily.Ranked
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
set_option backward.isDefEq.respectTransparency false

theorem spreadGenericComponent {X B : Scheme.{0}} [IsIntegral B]
    (p : X ⟶ B) [LocallyOfFinitePresentation p]
    [NoetherianSpace ↥(pullback p (B.fromSpecStalk (genericPoint B)))]
    {C : Set ↥(pullback p (B.fromSpecStalk (genericPoint B)))}
    (hc : C ∈ irreducibleComponents _)
    {x : ↥(pullback p (B.fromSpecStalk (genericPoint B)))}
    (hx : IsGenericPoint x C)
    (hs : x ∈ (pullback.snd p (B.fromSpecStalk (genericPoint B))).smoothLocus) :
    ∃ V : X.Opens, Smooth (V.ι ≫ p) ∧
      (∀ y : ↥(pullback p (B.fromSpecStalk (genericPoint B))),
        pullback.fst p (B.fromSpecStalk (genericPoint B)) y ∈ V →
        y ∉ ⋃₀ (irreducibleComponents _ \ {C})) ∧
      C ⊆ closure (C ∩ (pullback.fst p (B.fromSpecStalk (genericPoint B))) ⁻¹' (V : Set X)) := by
  let b := B.fromSpecStalk (genericPoint B)
  obtain ⟨ho, y, hy, hyo⟩ := componentGenericAvoid hc hx
    (pullback.snd p b).smoothLocus.isOpen hs
  obtain ⟨U, hu, eq⟩ := (pullback.fst p b).isEmbedding.isInducing.isOpen_iff.mp ho
  let W : X.Opens := ⟨U, hu⟩
  have hit : pullback.fst p b y ∈ W := (Set.ext_iff.mp eq y).mpr hyo
  obtain ⟨V, _, sm, avoid, dense⟩ := retainedSmoothComponent p W C
    (⋃₀ (irreducibleComponents _ \ {C})) hx.isIrreducible ⟨y, hy, hit⟩
    (fun z hz => ((Set.ext_iff.mp eq z).mp hz).2)
    (fun z hz => ((Set.ext_iff.mp eq z).mp hz).1)
  exact ⟨V, sm, avoid, dense⟩
#print axioms spreadGenericComponent
end Q473Plus.Effect.Payload.GeometricFamily.Ranked
