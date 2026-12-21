import Q473StrataTreeH
import Q473StrataSameH

namespace Q473Plus.Effect.Payload.GeometricFamily.Ranked
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6000000

theorem densePrincipalResidual915 {k : Type} [Field k] [CharZero k]
    (a : Ranked k) (ha : AtlasLocal a) [IsIntegral a.family.B]
    (dense : Dense a.family.base)
    (ih : ∀ c : Smaller rank a, AtlasLocal c.val → ∃ n, Tree c.val n)
    {V : a.family.B.Opens} (s : Γ(a.family.B, V)) (hs : s ≠ 0) :
    ∃ c : Smaller rank a, c.val.family = {a.family with base := a.family.base ∩
      (a.family.B.basicOpen s : Set ↥a.family.B)ᶜ} ∧ c.val.r = a.r ∧ c.val.d = a.d.pred ∧
      AtlasLocal c.val ∧ ∃ m, Tree c.val m := by
  have h := ha.dim
  rw [dense.closure_eq] at h
  let f : a.family.B → ↥(Set.univ : Set ↥a.family.B) := fun x => ⟨x,Set.mem_univ _⟩
  have emb : Topology.IsInducing f := by
    apply Topology.IsInducing.subtypeVal.of_comp_iff.mp
    exact Topology.IsInducing.id
  have hd : topologicalKrullDim a.family.B < a.d :=
    lt_of_le_of_lt emb.topologicalKrullDim_le h
  have nonneg : 0 ≤ topologicalKrullDim a.family.B := by
    unfold topologicalKrullDim
    obtain ⟨x⟩ := (inferInstance : Nonempty ↥a.family.B)
    letI : Nonempty (IrreducibleCloseds ↥a.family.B) :=
      ⟨⟨closure ({x} : Set ↥a.family.B), isIrreducible_singleton.closure, isClosed_closure⟩⟩
    apply Order.krullDim_nonneg
  have pos : 0 < a.d := by exact_mod_cast lt_of_le_of_lt nonneg hd
  have bd : topologicalKrullDim a.family.B ≤ (a.d.pred : ℕ) := by
    generalize topologicalKrullDim a.family.B = z at hd ⊢
    cases z with
    | bot => exact bot_le
    | coe z =>
      cases z with
      | top => simp at hd
      | coe n =>
        have hn : n < a.d := by exact_mod_cast hd
        exact_mod_cast Nat.le_pred_of_lt hn
  exact atlasPrincipalResidualLowerRank a ha (Nat.pred_lt pos.ne') bd s hs ih

end Q473Plus.Effect.Payload.GeometricFamily.Ranked
