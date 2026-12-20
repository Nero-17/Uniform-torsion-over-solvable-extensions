import AtlasStrat22Rank

namespace Q473Plus.Effect.FiniteProof.Strat22
open Payload Payload.GeometricFamily Payload.GeometricFamily.Ranked
open Topology TopologicalSpace AlgebraicGeometry
set_option backward.isDefEq.respectTransparency false
variable {K : Type} [Field K]

theorem base_reweight {G : GeometricFamily K} (h : Good G) {D : ℕ}
    (dim : topologicalKrullDim ↥(closure G.base) < D) : (size G).2 ≤ D := by
  obtain ⟨⟨F,r,d,bd,fd⟩,e,t⟩ := h
  change F = G at e
  subst F
  have em : IsInducing (Set.inclusion (subset_closure (s := G.base))) := by
    apply IsInducing.subtypeVal.of_comp_iff.mp
    exact IsInducing.subtypeVal
  let b : Ranked K := ⟨G,r,D,lt_of_le_of_lt em.topologicalKrullDim_le dim,fd⟩
  exact (least b rfl ⟨t.good,t.t,t.π,t.compact,t.compactBase,t.base,t.total,dim⟩).2

theorem base_drop {G H : GeometricFamily K} (g : Good G) (h : Good H)
    [IrreducibleSpace ↥(closure G.base)]
    (f : ↥(closure H.base) → ↥(closure G.base)) (emb : IsInducing f)
    (U : Set ↥(closure G.base)) (op : IsOpen U) (ne : U.Nonempty)
    (avoid : ∀ x, f x ∉ U) : (size H).2 < (size G).2 := by
  obtain ⟨⟨F,r,d,bd,fd⟩,e,t,eq⟩ := attained g
  change F = G at e
  subst F
  have hd : topologicalKrullDim ↥(closure G.base) < (size G).2 := by
    rw [← eq]
    exact t.dim
  have aux : ∃ D : ℕ, topologicalKrullDim ↥(closure G.base) ≤ D ∧ D < (size G).2 := by
    have pos : 0 ≤ topologicalKrullDim ↥(closure G.base) := by
      unfold topologicalKrullDim
      letI : Nonempty (IrreducibleCloseds ↥(closure G.base)) :=
        ⟨⟨Set.univ,⟨Set.univ_nonempty,PreirreducibleSpace.isPreirreducible_univ⟩,isClosed_univ⟩⟩
      exact Order.krullDim_nonneg
    generalize topologicalKrullDim ↥(closure G.base) = z at hd pos ⊢
    lift z to ℕ∞ using ne_of_gt (lt_of_lt_of_le (WithBot.bot_lt_coe (0 : ℕ∞)) pos)
    have hz : z < ((size G).2 : ℕ∞) := WithBot.coe_lt_coe.mp hd
    lift z to ℕ using ne_of_lt (lt_of_lt_of_le hz le_top)
    exact ⟨z,le_rfl,by exact_mod_cast hz⟩
  obtain ⟨D,dim,lt⟩ := aux
  let j : ↥(closure H.base) → ↥(Uᶜ : Set ↥(closure G.base)) := fun x => ⟨f x,avoid x⟩
  have ej : IsInducing j := IsInducing.subtypeVal.of_comp_iff.mp emb
  exact lt_of_le_of_lt (base_reweight h (lt_of_le_of_lt ej.topologicalKrullDim_le
    (complement_dim_lt dim op ne))) lt

#print axioms base_drop
end Q473Plus.Effect.FiniteProof.Strat22
