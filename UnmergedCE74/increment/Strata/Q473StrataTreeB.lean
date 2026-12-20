import Q473StrataTree

namespace Q473Plus.Effect.Payload.GeometricFamily.Ranked
open AlgebraicGeometry CategoryTheory Topology
set_option backward.isDefEq.respectTransparency false

theorem atlasPrincipalComplementTree {K : Type} [Field K] (a : Ranked K)
    [IsIntegral a.family.B] {D : ℕ} (hd : D < a.d)
    (dim : topologicalKrullDim a.family.B ≤ D)
    {V : a.family.B.Opens} (s : Γ(a.family.B, V)) (hs : s ≠ 0)
    (good : a.family.FibreAt ℂ)
    (ih : ∀ c : Smaller rank a, c.val.family.FibreAt ℂ → ∃ m, Tree c.val m) :
    ∃ p : Strata (Smaller (measure (fun _ : Ranked K => True)) ⟨a,trivial⟩),
      handles ⟨a,trivial⟩ {a.family with base := a.family.base ∩
        (a.family.B.basicOpen s : Set ↥a.family.B)ᶜ} p ∧
      ∀ c ∈ Machine.support p, ∃ m, Tree c.val.val m := by
  have live : (a.family.B.basicOpen s : Set ↥a.family.B).Nonempty := by
    by_contra he
    exact hs (eq_zero_of_basicOpen_eq_bot s
      (bot_unique fun p hp => (he ⟨p,hp⟩).elim))
  exact atlasOpenComplementTree a hd dim _ (a.family.B.basicOpen s).isOpen live good ih

end Q473Plus.Effect.Payload.GeometricFamily.Ranked
