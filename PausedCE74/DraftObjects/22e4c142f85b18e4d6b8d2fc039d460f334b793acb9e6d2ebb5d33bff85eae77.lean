import Q473StrataTreeH
import Q473Plus.Effect.RankZero

namespace Q473Plus.Effect.Payload.GeometricFamily.Ranked
open AlgebraicGeometry CategoryTheory Topology
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3200000

theorem atlasDensePrincipalResidual {K : Type} [Field K] (a : Ranked K)
    (ha : AtlasLocal a) [IsIntegral a.family.B] (dense : Dense a.family.base)
    {V : a.family.B.Opens} (s : Γ(a.family.B, V)) (hs : s ≠ 0)
    (ih : ∀ c : Smaller rank a, AtlasLocal c.val → ∃ m, Tree c.val m) :
    (a.d = 0 ∧ ∃ m, Tree a m) ∨ ∃ c : Smaller rank a, c.val.family = {a.family with base := a.family.base ∩
      (a.family.B.basicOpen s : Set ↥a.family.B)ᶜ} ∧ c.val.r = a.r ∧ c.val.d = a.d.pred ∧
      AtlasLocal c.val ∧ ∃ m, Tree c.val m ∧ Degree.familyBound c.val.family m := by
  by_cases zero : a.d = 0
  · left
    refine ⟨zero,?_⟩
    apply Tree.join a (.finite 0)
    · intro n occ
      have bound := empty_split a (Or.inr zero) n occ
      cases bound with
      | finite le => exact .finite le
    · intro c hc
      simp [Machine.support] at hc
  right
  let f : ↥a.family.B → ↥(closure a.family.base) := fun x => ⟨x,dense x⟩
  have emb : IsInducing f := by
    apply IsInducing.subtypeVal.of_comp_iff.mp
    exact IsInducing.id
  have dim : topologicalKrullDim a.family.B < a.d :=
    lt_of_le_of_lt emb.topologicalKrullDim_le ha.dim
  have bd : topologicalKrullDim a.family.B ≤ a.d.pred := by
    unfold topologicalKrullDim at dim ⊢
    have hh := Order.krullDim_lt_coe_iff.mp dim
    unfold Order.krullDim
    exact iSup_le fun l => Nat.cast_le.mpr (Nat.le_pred_of_lt (hh l))
  obtain ⟨c,eq,hr,hd,hc,m,t⟩ := atlasPrincipalResidualLowerRank a ha
    (Nat.pred_lt zero) bd s hs ih
  exact ⟨c,eq,hr,hd,hc,m,t,t.sound⟩

end Q473Plus.Effect.Payload.GeometricFamily.Ranked

