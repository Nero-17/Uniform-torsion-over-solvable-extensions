import ComponentAtlas75
import Q473StrataSameW
namespace Q473Plus.Effect.FiniteProof
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Payload.GeometricFamily
  Payload.GeometricFamily.Ranked
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3200000

theorem sameAffineAtlas90 {K : Type} [Field K] [Encodable K] [DecidableEq K] (a : Ranked K) (ha : AtlasLocal a)
    [IsIntegral a.family.B] [LocallyOfFinitePresentation a.family.π] {I : Type*} [Finite I]
    (U : I → Set ↥(pullback a.family.π (a.family.B.fromSpecStalk (genericPoint a.family.B))))
    (op : ∀ i, IsOpen (U i))
    (sm : ∀ i, U i ⊆ (pullback.snd a.family.π
      (a.family.B.fromSpecStalk (genericPoint a.family.B))).smoothLocus)
    (sep : ∀ i j, i ≠ j → Disjoint (U i) (U j))
    (parent : a.family.B.Opens) (mem : genericPoint a.family.B ∈ parent) :
    ∃ (V : I → a.family.X.Opens) (W : a.family.B.Opens), IsAffineOpen W ∧ (∃ b : Ranked K, b.family = a.family.rebase W.ι ∧ b.r = a.r ∧ b.d = a.d ∧ AtlasLocal b) ∧
      (∀ i, Smooth ((V i).ι ≫ a.family.π)) ∧
      genericPoint a.family.B ∈ W ∧ W ≤ parent ∧
      (∀ i j, i ≠ j → Disjoint ((V i : Set ↥a.family.X) ∩ a.family.π ⁻¹' (W : Set ↥a.family.B))
        ((V j : Set ↥a.family.X) ∩ a.family.π ⁻¹' (W : Set ↥a.family.B))) ∧
      ∀ i, (pullback.fst a.family.π (a.family.B.fromSpecStalk (genericPoint a.family.B))) ⁻¹'
        ((V i : Set ↥a.family.X) ∩ a.family.π ⁻¹' (W : Set ↥a.family.B)) = U i := by
  obtain ⟨V,W,hv,hw,sub,dis,fib⟩ := componentAtlas75 a ha U op sm sep parent mem
  obtain ⟨D,md,aff,le,_,_,_,b,e,hr,hd,hb⟩ :=
    sameFiniteShrink68 a ha (∅ : Finset Unit) (fun _ => parent) W (genericPoint a.family.B) hw (by simp)
  refine ⟨V,D,aff,⟨b,e,hr,hd,hb⟩,hv,md,le.trans sub,?_,?_⟩
  · intro i j hij
    exact Set.disjoint_left.mpr fun x hx hy =>
      Set.disjoint_left.mp (dis i j hij) ⟨hx.1,le hx.2⟩ ⟨hy.1,le hy.2⟩
  · intro i
    rw [← fib i]
    ext x
    exact ⟨fun h => ⟨h.1,le h.2⟩, fun h => ⟨h.1, (congrArg (fun y : a.family.B => y ∈ D) (genericPullbackPoint a.family.π x)).mpr md⟩⟩

#print axioms sameAffineAtlas90
end Q473Plus.Effect.FiniteProof
