import Q473StrataTreeB
import AtlasBaseOpen

namespace Q473Plus.Effect.Payload.GeometricFamily.Ranked
open AlgebraicGeometry CategoryTheory Topology
set_option backward.isDefEq.respectTransparency false

theorem atlasPrincipalResidualTree {K : Type} [Field K] (a : Ranked K)
    (ha : AtlasLocal a) [IsIntegral a.family.B] {D : ℕ} (hd : D < a.d)
    (dim : topologicalKrullDim a.family.B ≤ D)
    {V : a.family.B.Opens} (s : Γ(a.family.B, V)) (hs : s ≠ 0)
    (residual : a.family.base ⊆ (a.family.B.basicOpen s : Set ↥a.family.B)ᶜ)
    (ih : ∀ c : Smaller rank a, c.val.family.FibreAt ℂ → ∃ m, Tree c.val m) :
    ∃ m, Tree a m := by
  obtain ⟨p, hp, kids⟩ := atlasPrincipalComplementTree a hd dim s hs ha.good ih
  simp only [Set.inter_eq_self_of_subset_left residual] at hp
  exact Tree.join a p hp kids

end Q473Plus.Effect.Payload.GeometricFamily.Ranked
