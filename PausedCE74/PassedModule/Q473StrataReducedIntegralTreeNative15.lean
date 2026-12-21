import Q473StrataSameBaseReductionNative15
import AtlasRecursiveTree
import AtlasAssembleClosed
import AtlasRegularLocal
namespace Q473Plus.Effect.Payload.GeometricFamily.Ranked
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace Topology Scheme.IdealSheafData
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3200000
variable {K : Type} [Field K]

theorem reducedIntegralTreeNative15
    (step : ∀ c : Ranked K, AtlasRegular c → IsIntegral c.family.B →
      AlgebraicGeometry.IsReduced c.family.X → topologicalKrullDim c.family.B < c.d →
      (∀ u : Smaller rank c, AtlasLocal u.val → ∃ m, Tree u.val m) → ∃ m, Tree c m)
    (a : Ranked K) (ha : AtlasLocal a) : ∃ m, Tree a m := by
  refine atlasRecursiveTree ?_ a ha
  intro p hp dim ih
  letI := hp.aff
  letI := hp.t
  letI := hp.π
  letI := hp.compact
  letI : IsLocallyNoetherian p.family.B := LocallyOfFiniteType.isLocallyNoetherian p.family.t
  letI : AlgebraicGeometry.IsNoetherian p.family.B := by constructor
  suffices h : ∃ m, Tree p m ∧ Degree.familyBound p.family m by
    obtain ⟨m,t,_⟩ := h
    exact ⟨m,t⟩
  apply atlasAssembleClosed p hp.good
  intro Z _ b eq hr hd good ib
  let i := (vanishingIdeal Z).subschemeι
  have bd : topologicalKrullDim b.family.B < b.d := by
    rw [eq,hd]
    exact lt_of_le_of_lt ((p.family.closedRebaseDim Z).trans
      (topologicalKrullDim_subspace_le _ (Z : Set ↥p.family.B))) dim
  have hb : AtlasRegular b := by
    refine ⟨good,?_,?_,?_,?_,?_,?_,?_⟩
    · rw [eq]; exact inferInstanceAs (LocallyOfFiniteType (i ≫ p.family.t))
    · rw [eq]; exact inferInstanceAs (LocallyOfFiniteType (pullback.fst i p.family.π))
    · rw [eq]; exact QuasiCompact.compactSpace_of_compactSpace (pullback.snd i p.family.π)
    · rw [eq]; exact isAffine_of_isAffineHom i
    · rw [eq]; exact hp.base.pull i
    · rw [eq]; exact hp.total.pull (pullback.snd i p.family.π)
    · exact lt_of_le_of_lt (topologicalKrullDim_subspace_le _ _) bd
  obtain ⟨c,base,cr,cd,hc,red,_,back⟩ := sameBaseReductionNative15 b hb.toLocal
  have reg : AtlasRegular c := ⟨hc.good,hc.t,hc.π,hc.compact,
    by rw [base]; exact hb.aff, hc.base,hc.total,hc.dim⟩
  have ci : IsIntegral c.family.B := by rw [base]; exact ib
  have dc : topologicalKrullDim c.family.B < c.d := by rw [base,cd]; exact bd
  have kids : ∀ u : Smaller rank c, AtlasLocal u.val → ∃ m, Tree u.val m := by
    intro u hu
    have sm : Prod.Lex (· < ·) (· < ·) (u.val.r,u.val.d) (p.r,p.d) := by
      rw [← hr,← hd,← cr,← cd]
      exact u.property
    exact ih ⟨u.val,sm⟩ hu
  obtain ⟨m,tm⟩ := step c reg ci red dc kids
  exact ⟨m,back m tm⟩
end Q473Plus.Effect.Payload.GeometricFamily.Ranked

