import AtlasAnyClosed
import AtlasLocalClosed
import AtlasDominantTree

namespace Q473Plus.Effect.Payload.GeometricFamily.Ranked
open AlgebraicGeometry CategoryTheory Topology
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2700000

theorem atlasLocalPrincipalComplementTree {K : Type} [Field K] (a : Ranked K)
    (ha : AtlasLocal a) [IsIntegral a.family.B] {D : ℕ} (hd : D < a.d)
    (dim : topologicalKrullDim a.family.B ≤ D)
    {V : a.family.B.Opens} (s : Γ(a.family.B, V)) (hs : s ≠ 0)
    (ih : ∀ c : Smaller rank a, AtlasLocal c.val → ∃ m, Tree c.val m) :
    ∃ p : Strata (Smaller (measure (fun _ : Ranked K => True)) ⟨a,trivial⟩),
      handles ⟨a,trivial⟩ {a.family with base := a.family.base ∩
        (a.family.B.basicOpen s : Set ↥a.family.B)ᶜ} p ∧
      ∀ c ∈ Machine.support p, ∃ m, Tree c.val.val m := by
  have live : (a.family.B.basicOpen s : Set ↥a.family.B).Nonempty := by
    by_contra he
    exact hs (eq_zero_of_basicOpen_eq_bot s
      (bot_unique fun p hp => (he ⟨p,hp⟩).elim))
  let S : TopologicalSpace.Closeds a.family.B :=
    ⟨(a.family.B.basicOpen s : Set ↥a.family.B)ᶜ,
      (a.family.B.basicOpen s).isOpen.isClosed_compl⟩
  have small : topologicalKrullDim ↥S < D :=
    complement_dim_lt dim (a.family.B.basicOpen s).isOpen live
  obtain ⟨b,hb,hr,hd',_,_,lift⟩ := atlasBaseRestriction a S ha.good
    (lt_of_le_of_lt (topologicalKrullDim_subspace_le _ (a.family.closedRebase S).base)
      (lt_of_le_of_lt (a.family.closedRebaseDim S) small))
  have localB : AtlasLocal b := ha.closed S hb (by rw [hd']; exact small)
  have less : Prod.Lex (· < ·) (· < ·) (b.r,b.d) (a.r,a.d) := by
    rw [hr,hd']
    exact Prod.Lex.right _ hd
  let u : Smaller (measure (fun _ : Ranked K => True)) ⟨a,trivial⟩ :=
    ⟨⟨b,trivial⟩,less⟩
  refine ⟨.recurse u,fun n h => .recurse (Or.inr (lift n h)),?_⟩
  intro c hc
  have eq : c = u := by simpa [Machine.support] using hc
  subst c
  exact ih ⟨b,less⟩ localB

end Q473Plus.Effect.Payload.GeometricFamily.Ranked
