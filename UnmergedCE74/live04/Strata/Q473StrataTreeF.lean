import Q473StrataTreeE

namespace Q473Plus.Effect.Payload.GeometricFamily.Ranked
open AlgebraicGeometry CategoryTheory Topology
set_option backward.isDefEq.respectTransparency false

theorem atlasLocalPrincipalResidualTree {K : Type} [Field K] (a : Ranked K)
    (ha : AtlasLocal a) [IsIntegral a.family.B] {D : ℕ} (hd : D < a.d)
    (dim : topologicalKrullDim a.family.B ≤ D)
    {V : a.family.B.Opens} (s : Γ(a.family.B, V)) (hs : s ≠ 0)
    (residual : a.family.base ⊆ (a.family.B.basicOpen s : Set ↥a.family.B)ᶜ)
    (ih : ∀ c : Smaller rank a, AtlasLocal c.val → ∃ m, Tree c.val m) :
    ∃ m, Tree a m := by
  obtain ⟨p,hp,kids⟩ := atlasLocalPrincipalComplementTree a ha hd dim s hs ih
  refine Tree.join a p ?_ kids
  rintro n ⟨x,hx,e⟩
  exact hp n ⟨x,⟨hx.1,hx.2,residual hx.2⟩,e⟩

theorem atlasLocalPrincipalGluedTree {K : Type} [Field K] (a b : Ranked K)
    (hb : AtlasLocal b) [IsIntegral b.family.B] {D : ℕ}
    (hd : D < a.d) (dim : topologicalKrullDim b.family.B ≤ D)
    (hr : b.r = a.r) (he : b.d = a.d)
    {V : b.family.B.Opens} (s : Γ(b.family.B, V)) (hs : s ≠ 0)
    (residual : b.family.base ⊆ (b.family.B.basicOpen s : Set ↥b.family.B)ᶜ)
    (ih : ∀ c : Smaller rank a, AtlasLocal c.val → ∃ m, Tree c.val m)
    (glue : ∀ n, Tree b n → ∃ q, Tree a (max n q)) :
    ∃ m, Tree a m := by
  have sub : ∀ c : Smaller rank b, AtlasLocal c.val → ∃ m, Tree c.val m := by
    intro c hc
    have h := c.property
    change Prod.Lex (· < ·) (· < ·) (c.val.r,c.val.d) (b.r,b.d) at h
    rw [hr,he] at h
    exact ih ⟨c.val,h⟩ hc
  obtain ⟨n,t⟩ := atlasLocalPrincipalResidualTree b hb (hd.trans_eq he.symm) dim s hs residual sub
  obtain ⟨q,hq⟩ := glue n t
  exact ⟨max n q,hq⟩

end Q473Plus.Effect.Payload.GeometricFamily.Ranked
