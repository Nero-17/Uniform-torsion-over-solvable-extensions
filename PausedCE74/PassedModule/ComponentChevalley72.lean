import ComponentSpread72
import Q473StrataChevalleyO
namespace Q473Plus.Effect.FiniteProof
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace Payload.GeometricFamily.Ranked
set_option backward.isDefEq.respectTransparency false
theorem componentChevalley72 {X B : Scheme.{0}} [IsIntegral B]
    (p : X ⟶ B) [LocallyOfFinitePresentation p] [QuasiCompact p] [NoetherianSpace ↥X]
    [CompactSpace B] [QuasiSeparatedSpace B] {I : Type*} [Finite I]
    (U : I → Set ↥(pullback p (B.fromSpecStalk (genericPoint B))))
    (op : ∀ i, IsOpen (U i))
    (sm : ∀ i, U i ⊆ (pullback.snd p (B.fromSpecStalk (genericPoint B))).smoothLocus)
    (sep : ∀ i j, i ≠ j → Disjoint (U i) (U j))
    (parent : B.Opens) (mem : genericPoint B ∈ parent) :
    ∃ (V : I → X.Opens) (W : B.Opens), (∀ i, Smooth ((V i).ι ≫ p)) ∧
      genericPoint B ∈ W ∧ W ≤ parent ∧
      (∀ i j, i ≠ j → Disjoint ((V i : Set X) ∩ p ⁻¹' (W : Set B))
        ((V j : Set X) ∩ p ⁻¹' (W : Set B))) ∧
      ∀ i, (pullback.fst p (B.fromSpecStalk (genericPoint B))) ⁻¹'
        ((V i : Set X) ∩ p ⁻¹' (W : Set B)) = U i := by
  apply componentSpread72 p U op sm sep parent mem
  intro V i j _
  have hc : IsRetrocompact ((V i : Set X) ∩ (V j : Set X)) :=
    fun _ _ _ => NoetherianSpace.isCompact _
  exact chevalleyPieces p (hc.isConstructible ((V i).isOpen.inter (V j).isOpen))

#print axioms componentChevalley72
end Q473Plus.Effect.FiniteProof

