import Q473StrataReviewZ
import Q473StrataSameW
namespace Q473Plus.Effect.FiniteProof
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Payload.GeometricFamily Payload.GeometricFamily.Ranked TopologicalSpace
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6000000
theorem sameActualAtlas90 {K : Type} [Field K] [Encodable K] [DecidableEq K]
    (a : Ranked K) (ha : AtlasLocal a) [IsIntegral a.family.B]
    [LocallyOfFinitePresentation a.family.π] [QuasiCompact a.family.π]
    [NoetherianSpace a.family.X] [CompactSpace a.family.B]
    [NoetherianSpace ↥(pullback a.family.π (a.family.B.fromSpecStalk (genericPoint a.family.B)))]
    (parent : a.family.B.Opens) (mem : genericPoint a.family.B ∈ parent) (d : ℕ)
    (hit : ∀ C : ↥(irreducibleComponents ↥(pullback a.family.π (a.family.B.fromSpecStalk (genericPoint a.family.B)))),
      ¬ topologicalKrullDim ↥C.val < d.pred →
      C.property.1.genericPoint ∈ (pullback.snd a.family.π (a.family.B.fromSpecStalk (genericPoint a.family.B))).smoothLocus) :
    ∃ (V : {C : ↥(irreducibleComponents ↥(pullback a.family.π (a.family.B.fromSpecStalk (genericPoint a.family.B)))) //
      ¬ topologicalKrullDim ↥C.val < d.pred} → a.family.X.Opens) (W : a.family.B.Opens), IsAffineOpen W ∧ (∃ b : Ranked K, b.family = a.family.rebase W.ι ∧ b.r = a.r ∧ b.d = a.d ∧ AtlasLocal b) ∧
      genericPoint a.family.B ∈ W ∧ W ≤ parent ∧ (∀ i, Smooth ((V i).ι ≫ a.family.π)) ∧
      (∀ i, pullback.fst a.family.π (a.family.B.fromSpecStalk (genericPoint a.family.B)) i.val.property.1.genericPoint ∈
        ((V i : Set ↥a.family.X) ∩ a.family.π ⁻¹' (W : Set ↥a.family.B))) ∧
      (∀ i, (pullback.fst a.family.π (a.family.B.fromSpecStalk (genericPoint a.family.B))) ⁻¹'
        ((V i : Set ↥a.family.X) ∩ a.family.π ⁻¹' (W : Set ↥a.family.B)) ⊆ i.val.val) ∧
      ∀ i j, i ≠ j → Disjoint ((V i : Set ↥a.family.X) ∩ a.family.π ⁻¹' (W : Set ↥a.family.B))
        ((V j : Set ↥a.family.X) ∩ a.family.π ⁻¹' (W : Set ↥a.family.B)) := by
  have := ha.t
  haveI : IsLocallyNoetherian a.family.B := LocallyOfFiniteType.isLocallyNoetherian a.family.t
  haveI : AlgebraicGeometry.IsNoetherian a.family.B := by constructor
  haveI : NoetherianSpace a.family.B := inferInstance
  obtain ⟨V,W,hw,sub,hv,pt,inc,dis⟩ := shrinkActualComponents86 a.family.π parent mem d hit
  obtain ⟨D,md,aff,le,_,_,_,b,e,hr,hd,hb⟩ :=
    sameFiniteShrink68 a ha (∅ : Finset Unit) (fun _ => parent) W (genericPoint a.family.B) hw (by simp)
  refine ⟨V,D,aff,⟨b,e,hr,hd,hb⟩,md,le.trans sub,hv,?_,?_,?_⟩
  · intro i
    refine ⟨(pt i).1,?_⟩
    exact (congrArg (fun y : a.family.B => y ∈ D) (genericPullbackPoint a.family.π i.val.property.1.genericPoint)).mpr md
  · intro i x hx
    exact inc i (show x ∈ _ from ⟨hx.1,le hx.2⟩)
  · intro i j hij
    exact Set.disjoint_left.mpr fun x hx hy =>
      Set.disjoint_left.mp (dis i j hij) ⟨hx.1,le hx.2⟩ ⟨hy.1,le hy.2⟩

#print axioms sameActualAtlas90
end Q473Plus.Effect.FiniteProof
