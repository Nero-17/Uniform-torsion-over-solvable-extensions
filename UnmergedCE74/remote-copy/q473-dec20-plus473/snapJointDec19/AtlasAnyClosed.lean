import Q473Plus.Effect.ComplexAffine
import Q473Plus.Effect.BaseChangeRank
namespace Q473Plus.Effect.Payload.GeometricFamily.Ranked
open CategoryTheory AlgebraicGeometry Scheme.IdealSheafData Topology
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
variable {K : Type} [Field K]

theorem atlasBaseRestriction (a : Ranked K) (S : TopologicalSpace.Closeds a.family.B)
    (good : a.family.FibreAt ℂ) {d : ℕ}
    (dim : topologicalKrullDim ↥(a.family.closedRebase S).base < d) :
    ∃ b : Ranked K, b.family = a.family.closedRebase S ∧ b.r = a.r ∧ b.d = d ∧
      b.family.FibreAt ℂ ∧ AlgebraicGeometry.IsReduced b.family.B ∧
      ∀ n, ({a.family with base := a.family.base ∩ (S : Set ↥a.family.B)} :
        GeometricFamily K).occurs n → b.family.occurs n := by
  let b : Ranked K := ⟨a.family.closedRebase S,a.r,d,dim,fun x hx =>
    lt_of_le_of_lt (a.family.rebaseDim (vanishingIdeal S).subschemeι x)
      (a.fibre_dim ((vanishingIdeal S).subschemeι x) hx)⟩
  refine ⟨b,rfl,rfl,rfl,good.closedRebase S,vanishingSubscheme_reduced S,?_⟩
  rintro n ⟨x,hx,⟨e⟩⟩
  exact a.family.closedRebaseOccurs S (b := x) ⟨hx.1,hx.2.1⟩ hx.2.2 e

theorem atlasAnyClosed (a : Ranked K) (S : TopologicalSpace.Closeds a.family.B)
    (good : a.family.FibreAt ℂ) :
    ∃ b : Ranked K, b.family = a.family.closedRebase S ∧ b.r = a.r ∧ b.d = a.d ∧
      b.family.FibreAt ℂ ∧ AlgebraicGeometry.IsReduced b.family.B ∧
      ∀ n, ({a.family with base := a.family.base ∩ (S : Set ↥a.family.B)} :
        GeometricFamily K).occurs n → b.family.occurs n := by
  apply atlasBaseRestriction a S good
  let j := (vanishingIdeal S).subschemeι
  let f : ↥(a.family.closedRebase S).base → ↥a.family.base := fun x => ⟨j x.val,x.property⟩
  have emb : IsInducing f := by
    apply IsInducing.subtypeVal.of_comp_iff.mp
    exact j.isEmbedding.isInducing.comp IsInducing.subtypeVal
  exact lt_of_le_of_lt emb.topologicalKrullDim_le a.base_dim

theorem atlasSmallClosed (a : Ranked K) (S : TopologicalSpace.Closeds a.family.B)
    (good : a.family.FibreAt ℂ) {d : ℕ} (hd : d < a.d)
    (small : topologicalKrullDim ↥S < d) :
    ∃ b : Smaller rank a, b.val.family = a.family.closedRebase S ∧
      b.val.family.FibreAt ℂ ∧ AlgebraicGeometry.IsReduced b.val.family.B ∧
      ∀ n, ({a.family with base := a.family.base ∩ (S : Set ↥a.family.B)} :
        GeometricFamily K).occurs n → b.val.family.occurs n := by
  obtain ⟨b,hb,hr,hd',gb,red,lift⟩ := atlasBaseRestriction a S good
    (lt_of_le_of_lt (topologicalKrullDim_subspace_le _ (a.family.closedRebase S).base)
      (lt_of_le_of_lt (a.family.closedRebaseDim S) small))
  have h : Prod.Lex (· < ·) (· < ·) (b.r,b.d) (a.r,a.d) := by
    rw [hr,hd']
    exact Prod.Lex.right _ hd
  exact ⟨⟨b,h⟩,hb,gb,red,lift⟩

#print axioms atlasAnyClosed
#print axioms atlasSmallClosed
end Q473Plus.Effect.Payload.GeometricFamily.Ranked
