import Q473StrataReviewAA
import AtlasBaseOpen
namespace Q473Plus.Effect.Payload.GeometricFamily.Ranked
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
set_option backward.isDefEq.respectTransparency false

theorem shrinkAtlasLocal90 {k : Type} [Field k] (a : Ranked k) (ha : AtlasLocal a)
    [IsIntegral a.family.B] [LocallyOfFinitePresentation a.family.π]
    (parent : a.family.B.Opens) (mem : genericPoint a.family.B ∈ parent) (d : ℕ)
    (hit : ∀ C : ↥(irreducibleComponents ↥(pullback a.family.π (a.family.B.fromSpecStalk (genericPoint a.family.B)))),
      ¬ topologicalKrullDim ↥C.val < d.pred →
      C.property.1.genericPoint ∈ (pullback.snd a.family.π (a.family.B.fromSpecStalk (genericPoint a.family.B))).smoothLocus) :
    ∃ (V : {C : ↥(irreducibleComponents ↥(pullback a.family.π (a.family.B.fromSpecStalk (genericPoint a.family.B)))) //
      ¬ topologicalKrullDim ↥C.val < d.pred} → a.family.X.Opens) (W : a.family.B.Opens),
      genericPoint a.family.B ∈ W ∧ W ≤ parent ∧ (∀ i, Smooth ((V i).ι ≫ a.family.π)) ∧
      (∀ i, pullback.fst a.family.π (a.family.B.fromSpecStalk (genericPoint a.family.B)) i.val.property.1.genericPoint ∈
        ((V i : Set a.family.X) ∩ a.family.π ⁻¹' (W : Set a.family.B))) ∧
      (∀ i, (pullback.fst a.family.π (a.family.B.fromSpecStalk (genericPoint a.family.B))) ⁻¹'
        ((V i : Set a.family.X) ∩ a.family.π ⁻¹' (W : Set a.family.B)) ⊆ i.val.val) ∧
      ∀ i j, i ≠ j → Disjoint ((V i : Set a.family.X) ∩ a.family.π ⁻¹' (W : Set a.family.B))
        ((V j : Set a.family.X) ∩ a.family.π ⁻¹' (W : Set a.family.B)) := by
  haveI := ha.t
  haveI := ha.π
  haveI := ha.compact
  haveI := ha.compactBase
  haveI : IsLocallyNoetherian a.family.B := LocallyOfFiniteType.isLocallyNoetherian a.family.t
  haveI : IsLocallyNoetherian a.family.X := LocallyOfFiniteType.isLocallyNoetherian a.family.π
  haveI : AlgebraicGeometry.IsNoetherian a.family.X := by constructor
  haveI : AlgebraicGeometry.IsNoetherian a.family.B := by constructor
  exact shrinkNoetherian90 a.family.π parent mem d hit

#print axioms shrinkAtlasLocal90
end Q473Plus.Effect.Payload.GeometricFamily.Ranked
