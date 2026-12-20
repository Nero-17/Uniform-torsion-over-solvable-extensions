import AtlasRegularLocal
import CommonSmoothOpen

namespace Q473Plus.Effect.Payload.GeometricFamily.Ranked
open CategoryTheory AlgebraicGeometry TopologicalSpace
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000

theorem sameClosureTreeWitness {k : Type} [Field k] (a : Ranked k) (ha : AtlasRegular a)
    (ih : ∀ c : Smaller rank a, AtlasLocal c.val → ∃ n, Tree c.val n) :
    ∃ b : Ranked k, AtlasRegular b ∧ AtlasLocal b ∧ b.r = a.r ∧ b.d = a.d ∧
      topologicalKrullDim b.family.B < b.d ∧
      (∀ n, a.family.occurs n → b.family.occurs n) ∧
      (∀ c : Smaller rank b, AtlasLocal c.val → ∃ n, Tree c.val n) ∧
      (∀ m, Tree b m → Tree a m) := by
  obtain ⟨b,hb,hr,hd,dim,lift⟩ := atlasOnClosure a ha
  refine ⟨b,hb,hb.toLocal,hr,hd,dim,lift,?_,?_⟩
  · intro c hc
    have h := c.property
    change Prod.Lex (· < ·) (· < ·) (c.val.r,c.val.d) (b.r,b.d) at h
    rw [hr,hd] at h
    exact ih ⟨c.val,h⟩ hc
  · intro m tree
    refine Tree.node a (.finite m) ?_ (fun _ => none) m rfl ?_
    · intro n h
      obtain ⟨x,hx,⟨e⟩⟩ := lift n h
      obtain ⟨fin,le⟩ := tree.sound x hx
      exact .finite (le_trans (by simpa using Nat.card_le_card_of_injective e e.injective) le)
    · intro c hc
      cases hc

theorem sameLocalClosureTrees {k : Type} [Field k] (a : Ranked k) (ha : AtlasLocal a)
    (ih : ∀ c : Smaller rank a, AtlasLocal c.val → ∃ n, Tree c.val n)
    (step : ∀ b : Ranked k, b.r = a.r → b.d = a.d → AtlasRegular b →
      topologicalKrullDim b.family.B < b.d →
      (∀ c : Smaller rank b, AtlasLocal c.val → ∃ n, Tree c.val n) → ∃ n, Tree b n) :
    ∃ m, Tree a m := by
  apply atlasLocalTree a ha
  intro x xr xd hx
  have recur : ∀ c : Smaller rank x, AtlasLocal c.val → ∃ n, Tree c.val n := by
    intro c hc
    have h := c.property
    change Prod.Lex (· < ·) (· < ·) (c.val.r,c.val.d) (x.r,x.d) at h
    rw [xr,xd] at h
    exact ih ⟨c.val,h⟩ hc
  obtain ⟨b,hb,_,hr,hd,dim,_,kids,back⟩ := sameClosureTreeWitness x hx recur
  obtain ⟨m,tree⟩ := step b (hr.trans xr) (hd.trans xd) hb dim kids
  exact ⟨m,back m tree⟩

#print axioms sameLocalClosureTrees
end Q473Plus.Effect.Payload.GeometricFamily.Ranked
