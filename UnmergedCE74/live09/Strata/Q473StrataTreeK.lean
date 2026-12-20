import AtlasLocalIntegralStep
import Q473StrataTreeF
import AtlasRegularLocal

namespace Q473Plus.Effect.Payload.GeometricFamily.Ranked
open CategoryTheory AlgebraicGeometry Topology
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4200000

theorem atlasClosureComponentResidual {K : Type} [Field K] (a : Ranked K)
    (ha : AtlasRegular a) (pos : a.d ≠ 0)
    (charts : ∀ b : Ranked K, AtlasRegular b → b.r = a.r → b.d = a.d →
      topologicalKrullDim b.family.B < b.d → IsAffine b.family.X ∧
      (∀ z, topologicalKrullDim ↥(b.family.π ⁻¹' {z}) < b.r))
    (ih : ∀ c : Smaller rank a, AtlasLocal c.val → ∃ m, Tree c.val m)
    (step : ∀ b : Ranked K, b.r = a.r → b.d = a.d → IsIntegral b.family.B →
      IsIntegral b.family.X → IsAffine b.family.X → IsDominant b.family.π →
      IsAffine b.family.B → AtlasLocal b →
      (∀ z, topologicalKrullDim ↥(b.family.π ⁻¹' {z}) < b.r) →
      (∃ m, Tree b m) ∨ ∃ (V : b.family.B.Opens) (s : Γ(b.family.B,V)),
        s ≠ 0 ∧ b.family.base ⊆ (b.family.B.basicOpen s : Set ↥b.family.B)ᶜ) :
    ∃ m, Tree a m := by
  obtain ⟨b,hb,hr,hd,dim,lift⟩ := atlasOnClosure a ha
  obtain ⟨aff,fib⟩ := charts b hb hr hd dim
  have := hb.aff
  have := hb.t
  have := hb.π
  have nb : IsLocallyNoetherian b.family.B := LocallyOfFiniteType.isLocallyNoetherian b.family.t
  have nx : IsLocallyNoetherian b.family.X := LocallyOfFiniteType.isLocallyNoetherian b.family.π
  have noeth : AlgebraicGeometry.IsNoetherian b.family.B := by constructor
  have bd : topologicalKrullDim b.family.B ≤ b.d.pred := by
    unfold topologicalKrullDim at dim ⊢
    have hh := Order.krullDim_lt_coe_iff.mp dim
    unfold Order.krullDim
    exact iSup_le fun l => Nat.cast_le.mpr (Nat.le_pred_of_lt (hh l))
  have low : b.d.pred < b.d := Nat.pred_lt (by rw [hd]; exact pos)
  have sub : ∀ c : Smaller rank b, AtlasLocal c.val → ∃ m, Tree c.val m := by
    intro c hc
    have l := c.property
    change Prod.Lex (· < ·) (· < ·) (c.val.r,c.val.d) (b.r,b.d) at l
    rw [hr,hd] at l
    exact ih ⟨c.val,l⟩ hc
  have tree : ∃ m, Tree b m ∧ Degree.familyBound b.family m := by
    apply atlasLocalIntegralStep b fib low bd hb.toLocal sub
    intro x xr xd ib ix ax dom tb px dx fx ab hx
    rcases step x (xr.trans hr) (xd.trans hd) ib ix ax dom (ab hb.aff) hx fx with
      done | ⟨V,s,hs,covered⟩
    · exact done
    apply atlasLocalPrincipalResidualTree x hx (low.trans_eq xd.symm) dx s hs covered
    intro c hc
    have l := c.property
    change Prod.Lex (· < ·) (· < ·) (c.val.r,c.val.d) (x.r,x.d) at l
    rw [xr,xd] at l
    exact sub ⟨c.val,l⟩ hc
  obtain ⟨m,t,_⟩ := tree
  apply Tree.join a (.finite m)
  · intro n h
    obtain ⟨z,hz,⟨e⟩⟩ := lift n h
    obtain ⟨fin,le⟩ := t.sound z hz
    exact .finite (le_trans (by simpa using Nat.card_le_card_of_injective e e.injective) le)
  · intro c hc
    simp [Machine.support] at hc

end Q473Plus.Effect.Payload.GeometricFamily.Ranked
