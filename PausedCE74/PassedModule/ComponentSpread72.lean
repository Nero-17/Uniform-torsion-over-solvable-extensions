import ComponentParentOpen68
import Q473StrataTreeO
import Q473StrataReviewW

namespace Q473Plus.Effect.FiniteProof
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Payload.GeometricFamily.Ranked
set_option backward.isDefEq.respectTransparency false

theorem componentSpread72 {X B : Scheme.{0}} [IsIntegral B]
    (p : X ⟶ B) [LocallyOfFinitePresentation p] {I : Type*} [Finite I]
    (U : I → Set ↥(pullback p (B.fromSpecStalk (genericPoint B))))
    (op : ∀ i, IsOpen (U i))
    (sm : ∀ i, U i ⊆ (pullback.snd p (B.fromSpecStalk (genericPoint B))).smoothLocus)
    (sep : ∀ i j, i ≠ j → Disjoint (U i) (U j))
    (parent : B.Opens) (mem : genericPoint B ∈ parent)
    (pieces : ∀ V : I → X.Opens, ∀ i j, i ≠ j → ∃ s : Finset (Set ↥B × Set ↥B),
      (∀ t ∈ s, IsOpen t.1 ∧ IsClosed t.2) ∧
      p '' ((V i : Set X) ∩ (V j : Set X)) = ⋃ t ∈ s, t.1 ∩ t.2) :
    ∃ (V : I → X.Opens) (W : B.Opens), (∀ i, Smooth ((V i).ι ≫ p)) ∧
      genericPoint B ∈ W ∧ W ≤ parent ∧
      (∀ i j, i ≠ j → Disjoint ((V i : Set X) ∩ p ⁻¹' (W : Set B))
        ((V j : Set X) ∩ p ⁻¹' (W : Set B))) ∧
      ∀ i, (pullback.fst p (B.fromSpecStalk (genericPoint B))) ⁻¹'
        ((V i : Set X) ∩ p ⁻¹' (W : Set B)) = U i := by
  obtain ⟨V,hv,eq,avoid⟩ := spreadSeparatedOpens68 p U op sm sep
  have separated : ∀ i j, i ≠ j → ∀ x : X, p x = genericPoint B →
      x ∈ V i → x ∉ V j := by
    intro i j hij x hx
    obtain ⟨y,rfl⟩ := genericPullbackLift p x hx
    exact avoid i j hij y
  have generic : ∀ D : Set ↥B, IsOpen D → D.Nonempty → genericPoint B ∈ D := by
    rintro D hD ⟨x,hx⟩
    exact (genericPoint_specializes x).mem_open hD hx
  obtain ⟨W,ow,hw,sub,_,_,dis,agree⟩ := componentParentOpen68
    (fun x : X => p x) p.continuous (genericPoint B) generic parent parent.isOpen mem
    (fun i => (V i : Set X)) (fun i => (V i).isOpen) separated (pieces V)
  refine ⟨V,⟨W,ow⟩,hv,hw,sub,dis,?_⟩
  intro i
  ext x
  exact (agree i _ (genericPullbackPoint p x)).trans (Set.ext_iff.mp (eq i) x)

end Q473Plus.Effect.FiniteProof
