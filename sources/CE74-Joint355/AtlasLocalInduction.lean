import AtlasBaseOpen
namespace Q473Plus.Effect.Payload.GeometricFamily.Ranked
open CategoryTheory AlgebraicGeometry TopologicalSpace
set_option maxHeartbeats 2700000
variable {k : Type} [Field k]

theorem atlasLocalInduction
    (step : ∀ a : Ranked k, AtlasRegular a → topologicalKrullDim a.family.B < a.d →
      ∃ p : Strata (Smaller (measure (fun _ : Ranked k => True)) ⟨a,trivial⟩),
        handles ⟨a,trivial⟩ a.family p ∧ ∀ c ∈ Machine.support p, AtlasLocal c.val.val)
    (a : Ranked k) (ha : AtlasLocal a) : ∃ m, Tree a m := by
  apply atlasLocalTree a ha
  intro x xr xd hx
  obtain ⟨b,hb,hr,hd,dim,lift⟩ := atlasOnClosure x hx
  obtain ⟨p,hp,sub⟩ := step b hb dim
  have kids : ∀ c ∈ Machine.support p, ∃ n, Tree c.val.val n := by
    intro c hc
    exact atlasLocalInduction step c.val.val (sub c hc)
  obtain ⟨m,t⟩ := Tree.join b p hp kids
  apply Tree.join x (.finite m)
  · intro n h
    obtain ⟨z,hz,⟨e⟩⟩ := lift n h
    obtain ⟨fin,le⟩ := t.sound z hz
    exact .finite (le_trans (by simpa using Nat.card_le_card_of_injective e e.injective) le)
  · intro c hc
    simp [Machine.support] at hc
termination_by (a.r,a.d)
decreasing_by
  change Prod.Lex (· < ·) (· < ·) (c.val.val.r,c.val.val.d) (a.r,a.d)
  rw [← xr,← xd,← hr,← hd]
  exact c.property
#print axioms atlasLocalInduction
end Q473Plus.Effect.Payload.GeometricFamily.Ranked
