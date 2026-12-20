import AtlasLocalInduction
namespace Q473Plus.Effect.Payload.GeometricFamily.Ranked
open CategoryTheory AlgebraicGeometry TopologicalSpace
set_option maxHeartbeats 2700000
variable {k : Type} [Field k]

theorem atlasRecursiveTree
    (step : ∀ a : Ranked k, AtlasRegular a → topologicalKrullDim a.family.B < a.d →
      (∀ c : Smaller rank a, AtlasLocal c.val → ∃ m, Tree c.val m) → ∃ m, Tree a m)
    (a : Ranked k) (ha : AtlasLocal a) : ∃ m, Tree a m := by
  apply atlasLocalTree a ha
  intro x xr xd hx
  obtain ⟨b,hb,hr,hd,dim,lift⟩ := atlasOnClosure x hx
  have kids : ∀ c : Smaller rank b, AtlasLocal c.val → ∃ n, Tree c.val n := by
    intro c hc
    exact atlasRecursiveTree step c.val hc
  obtain ⟨m,t⟩ := step b hb dim kids
  apply Tree.join x (.finite m)
  · intro n h
    obtain ⟨z,hz,⟨e⟩⟩ := lift n h
    obtain ⟨fin,le⟩ := t.sound z hz
    exact .finite (le_trans (by simpa using Nat.card_le_card_of_injective e e.injective) le)
  · intro c hc
    simp [Machine.support] at hc
termination_by (a.r,a.d)
decreasing_by
  change Prod.Lex (· < ·) (· < ·) (c.val.r,c.val.d) (a.r,a.d)
  rw [← xr,← xd,← hr,← hd]
  exact c.property
#print axioms atlasRecursiveTree
end Q473Plus.Effect.Payload.GeometricFamily.Ranked

