import Q473StrataTreeH
import AtlasRegularLocal

namespace Q473Plus.Effect.Payload.GeometricFamily.Ranked
open AlgebraicGeometry CategoryTheory Topology
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3600000

theorem atlasClosureResidualStep {K : Type} [Field K] (a : Ranked K)
    (ha : AtlasRegular a) (pos : a.d ≠ 0)
    (ih : ∀ c : Smaller rank a, AtlasLocal c.val → ∃ m, Tree c.val m) :
    ∃ b : Ranked K, AtlasRegular b ∧ b.r = a.r ∧ b.d = a.d ∧
      (∀ n, a.family.occurs n → b.family.occurs n) ∧
      (∀ [IsIntegral b.family.B] {V : b.family.B.Opens} (s : Γ(b.family.B,V)), s ≠ 0 →
        ∃ c : Smaller rank a, c.val.family = {b.family with base := b.family.base ∩
          (b.family.B.basicOpen s : Set ↥b.family.B)ᶜ} ∧ c.val.r = a.r ∧
          c.val.d = a.d.pred ∧ AtlasLocal c.val ∧ ∃ m, Tree c.val m) := by
  obtain ⟨b,hb,hr,hd,dim,lift⟩ := atlasOnClosure a ha
  refine ⟨b,hb,hr,hd,lift,?_⟩
  intro inst V s hs
  have bd : topologicalKrullDim b.family.B ≤ b.d.pred := by
    unfold topologicalKrullDim at dim ⊢
    have hh := Order.krullDim_lt_coe_iff.mp dim
    unfold Order.krullDim
    exact iSup_le fun l => Nat.cast_le.mpr (Nat.le_pred_of_lt (hh l))
  have less (c : Smaller rank b) : Prod.Lex (· < ·) (· < ·) (c.val.r,c.val.d) (a.r,a.d) := by
    rw [← hr,← hd]
    exact c.property
  have localB : AtlasLocal b := ⟨hb.good,hb.t,hb.π,hb.compact,
    by have := hb.aff; infer_instance,hb.base,hb.total,hb.dim⟩
  obtain ⟨c,eq,r,d,hc,t⟩ := atlasPrincipalResidualLowerRank b localB
    (Nat.pred_lt (show b.d ≠ 0 by rw [hd]; exact pos)) bd s hs
    (fun x hx => ih ⟨x.val,less x⟩ hx)
  exact ⟨⟨c.val,less c⟩,eq,r.trans hr,d.trans (congrArg Nat.pred hd),hc,t⟩

end Q473Plus.Effect.Payload.GeometricFamily.Ranked
