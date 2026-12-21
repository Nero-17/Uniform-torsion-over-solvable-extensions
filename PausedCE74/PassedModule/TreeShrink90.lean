import Q473StrataReviewZ
import TreeStalk90
namespace Q473Plus.Effect.Payload.GeometricFamily.Ranked
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
set_option backward.isDefEq.respectTransparency false

theorem shrinkActualStalk90 {X B : Scheme.{0}} [IsIntegral B]
    (p : X ⟶ B) [LocallyOfFinitePresentation p] [QuasiCompact p]
    [NoetherianSpace X] [CompactSpace B] [QuasiSeparatedSpace B]
    [NoetherianSpace ↥(pullback p (B.fromSpecStalk (genericPoint B)))]
    (parent : B.Opens) (mem : genericPoint B ∈ parent) (d : ℕ)
    (hit : ∀ C : ↥(irreducibleComponents ↥(pullback p (B.fromSpecStalk (genericPoint B)))),
      ¬ topologicalKrullDim ↥C.val < d.pred →
      ((pullback.snd p (B.fromSpecStalk (genericPoint B))).stalkMap C.property.1.genericPoint).hom.FormallySmooth) :
    ∃ (V : {C : ↥(irreducibleComponents ↥(pullback p (B.fromSpecStalk (genericPoint B)))) //
      ¬ topologicalKrullDim ↥C.val < d.pred} → X.Opens) (W : B.Opens),
      genericPoint B ∈ W ∧ W ≤ parent ∧ (∀ i, Smooth ((V i).ι ≫ p)) ∧
      (∀ i, pullback.fst p (B.fromSpecStalk (genericPoint B)) i.val.property.1.genericPoint ∈
        ((V i : Set X) ∩ p ⁻¹' (W : Set B))) ∧
      (∀ i, (pullback.fst p (B.fromSpecStalk (genericPoint B))) ⁻¹'
        ((V i : Set X) ∩ p ⁻¹' (W : Set B)) ⊆ i.val.val) ∧
      (∀ i : {C : ↥(irreducibleComponents ↥(pullback p (B.fromSpecStalk (genericPoint B)))) // ¬ topologicalKrullDim ↥C.val < d.pred}, pullback.fst p (B.fromSpecStalk (genericPoint B)) i.val.property.1.genericPoint ∈
        p.smoothLocus) ∧
      ∀ i j, i ≠ j → Disjoint ((V i : Set X) ∩ p ⁻¹' (W : Set B))
        ((V j : Set X) ∩ p ⁻¹' (W : Set B)) := by
  obtain ⟨V,W,hW,sub,sm,memV,inside,sep⟩ :=
    shrinkActualComponents86 p parent mem d
      (fun C h => Scheme.Hom.mem_smoothLocus.mpr (hit C h))
  refine ⟨V,W,hW,sub,sm,memV,inside,?_,sep⟩
  intro i
  exact (genericImageStalkSmooth90 p i.val.property.1.genericPoint
    (hit i.val i.property)).2.1

#print axioms shrinkActualStalk90
end Q473Plus.Effect.Payload.GeometricFamily.Ranked