import Q473StrataReviewZ
namespace Q473Plus.Effect.Payload.GeometricFamily.Ranked
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
set_option backward.isDefEq.respectTransparency false

theorem shrinkNoetherian90 {X B : Scheme.{0}} [IsIntegral B]
    (p : X ⟶ B) [LocallyOfFinitePresentation p] [QuasiCompact p]
    [NoetherianSpace X] [CompactSpace B] [QuasiSeparatedSpace B]
    (parent : B.Opens) (mem : genericPoint B ∈ parent) (d : ℕ)
    (hit : ∀ C : ↥(irreducibleComponents ↥(pullback p (B.fromSpecStalk (genericPoint B)))),
      ¬ topologicalKrullDim ↥C.val < d.pred →
      C.property.1.genericPoint ∈ (pullback.snd p (B.fromSpecStalk (genericPoint B))).smoothLocus) :
    ∃ (V : {C : ↥(irreducibleComponents ↥(pullback p (B.fromSpecStalk (genericPoint B)))) //
      ¬ topologicalKrullDim ↥C.val < d.pred} → X.Opens) (W : B.Opens),
      genericPoint B ∈ W ∧ W ≤ parent ∧ (∀ i, Smooth ((V i).ι ≫ p)) ∧
      (∀ i, pullback.fst p (B.fromSpecStalk (genericPoint B)) i.val.property.1.genericPoint ∈
        ((V i : Set X) ∩ p ⁻¹' (W : Set B))) ∧
      (∀ i, (pullback.fst p (B.fromSpecStalk (genericPoint B))) ⁻¹'
        ((V i : Set X) ∩ p ⁻¹' (W : Set B)) ⊆ i.val.val) ∧
      ∀ i j, i ≠ j → Disjoint ((V i : Set X) ∩ p ⁻¹' (W : Set B))
        ((V j : Set X) ∩ p ⁻¹' (W : Set B)) := by
  letI : NoetherianSpace ↥(pullback p (B.fromSpecStalk (genericPoint B))) :=
    (pullback.fst p (B.fromSpecStalk (genericPoint B))).isEmbedding.isInducing.noetherianSpace
  exact shrinkActualComponents86 p parent mem d hit

#print axioms shrinkNoetherian90
end Q473Plus.Effect.Payload.GeometricFamily.Ranked
