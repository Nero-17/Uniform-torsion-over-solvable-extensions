import ComponentChevalley72
import AtlasBaseOpen

namespace Q473Plus.Effect.FiniteProof
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace Payload.GeometricFamily
  Payload.GeometricFamily.Ranked
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3200000

theorem componentAtlas75 {K : Type} [Field K] (a : Ranked K) (ha : AtlasLocal a)
    [IsIntegral a.family.B] [LocallyOfFinitePresentation a.family.π] {I : Type*} [Finite I]
    (U : I → Set ↥(pullback a.family.π (a.family.B.fromSpecStalk (genericPoint a.family.B))))
    (op : ∀ i, IsOpen (U i))
    (sm : ∀ i, U i ⊆ (pullback.snd a.family.π
      (a.family.B.fromSpecStalk (genericPoint a.family.B))).smoothLocus)
    (sep : ∀ i j, i ≠ j → Disjoint (U i) (U j))
    (parent : a.family.B.Opens) (mem : genericPoint a.family.B ∈ parent) :
    ∃ (V : I → a.family.X.Opens) (W : a.family.B.Opens),
      (∀ i, Smooth ((V i).ι ≫ a.family.π)) ∧
      genericPoint a.family.B ∈ W ∧ W ≤ parent ∧
      (∀ i j, i ≠ j → Disjoint ((V i : Set ↥a.family.X) ∩ a.family.π ⁻¹' (W : Set ↥a.family.B))
        ((V j : Set ↥a.family.X) ∩ a.family.π ⁻¹' (W : Set ↥a.family.B))) ∧
      ∀ i, (pullback.fst a.family.π (a.family.B.fromSpecStalk (genericPoint a.family.B))) ⁻¹'
        ((V i : Set ↥a.family.X) ∩ a.family.π ⁻¹' (W : Set ↥a.family.B)) = U i := by
  letI := ha.t
  letI := ha.π
  letI := ha.compactBase
  letI := ha.compact
  letI : IsLocallyNoetherian a.family.B := LocallyOfFiniteType.isLocallyNoetherian a.family.t
  letI : IsLocallyNoetherian a.family.X := LocallyOfFiniteType.isLocallyNoetherian a.family.π
  letI : AlgebraicGeometry.IsNoetherian a.family.B := by constructor
  letI : AlgebraicGeometry.IsNoetherian a.family.X := by constructor

  letI : QuasiCompact a.family.π := by
    constructor
    intros
    exact NoetherianSpace.isCompact _
  exact componentChevalley72 a.family.π U op sm sep parent mem

end Q473Plus.Effect.FiniteProof


