import Q473StrataTreeG

namespace Q473Plus.Effect.Payload.GeometricFamily.Ranked
open AlgebraicGeometry CategoryTheory Topology
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3200000

theorem atlasPrincipalResidualLowerRank {K : Type} [Field K] (a : Ranked K)
    (ha : AtlasLocal a) [IsIntegral a.family.B] {D : ℕ} (hd : D < a.d)
    (dim : topologicalKrullDim a.family.B ≤ D)
    {V : a.family.B.Opens} (s : Γ(a.family.B, V)) (hs : s ≠ 0)
    (ih : ∀ c : Smaller rank a, AtlasLocal c.val → ∃ m, Tree c.val m) :
    ∃ c : Smaller rank a, c.val.family = {a.family with base := a.family.base ∩
      (a.family.B.basicOpen s : Set ↥a.family.B)ᶜ} ∧ c.val.r = a.r ∧ c.val.d = D ∧
      AtlasLocal c.val ∧ ∃ m, Tree c.val m := by
  obtain ⟨b,eq,hr,_,hb,_⟩ := atlasActualPrincipalResidual a ha hd dim s hs ih
  let Z : Set ↥a.family.B := (a.family.B.basicOpen s : Set ↥a.family.B)ᶜ
  have live : (a.family.B.basicOpen s : Set ↥a.family.B).Nonempty := by
    by_contra he
    exact hs (eq_zero_of_basicOpen_eq_bot s
      (bot_unique fun p hp => (he ⟨p,hp⟩).elim))
  have small : topologicalKrullDim ↥Z < D :=
    complement_dim_lt dim (a.family.B.basicOpen s).isOpen live
  have closedDim : topologicalKrullDim ↥(closure b.family.base) < D := by
    rw [eq]
    change topologicalKrullDim ↥(closure (a.family.base ∩ Z)) < D
    have le : closure (a.family.base ∩ Z) ⊆ Z :=
      closure_minimal Set.inter_subset_right (a.family.B.basicOpen s).isOpen.isClosed_compl
    have emb : IsInducing (Set.inclusion le) := by
      constructor
      exact (induced_compose (f := Set.inclusion le) (g := (Subtype.val : ↥Z → ↥a.family.B))).symm
    exact lt_of_le_of_lt emb.topologicalKrullDim_le small
  have incl : b.family.base ⊆ closure b.family.base := subset_closure
  have emb : IsInducing (Set.inclusion incl) := by
    constructor
    exact (induced_compose (f := Set.inclusion incl)
      (g := (Subtype.val : ↥(closure b.family.base) → ↥b.family.B))).symm
  let c : Ranked K := ⟨b.family,b.r,D,lt_of_le_of_lt emb.topologicalKrullDim_le closedDim,
    b.fibre_dim⟩
  have hc : AtlasLocal c := ⟨hb.good,hb.t,hb.π,hb.compact,hb.compactBase,hb.base,hb.total,closedDim⟩
  have less : Prod.Lex (· < ·) (· < ·) (b.r,D) (a.r,a.d) := by
    rw [hr]
    exact Prod.Lex.right _ hd
  exact ⟨⟨c,less⟩,eq,hr,rfl,hc,ih ⟨c,less⟩ hc⟩

end Q473Plus.Effect.Payload.GeometricFamily.Ranked
