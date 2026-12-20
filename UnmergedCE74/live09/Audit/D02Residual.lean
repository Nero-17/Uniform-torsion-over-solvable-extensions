import Q473StrataTreeI

namespace Q473Plus.Effect.Payload.GeometricFamily.Ranked
open AlgebraicGeometry CategoryTheory Topology

set_option backward.isDefEq.respectTransparency false in
theorem d02_residual_bound_of_chart_point {K : Type} [Field K] (a : Ranked K)
    (ha : AtlasLocal a) [IsIntegral a.family.B] (dense : Dense a.family.base)
    {V : a.family.B.Opens} (s : Γ(a.family.B, V))
    (x : a.family.B) (hx : x ∈ a.family.B.basicOpen s)
    (ih : ∀ c : Smaller rank a, AtlasLocal c.val → ∃ m, Tree c.val m) :
    (a.d = 0 ∧ ∃ m, Degree.familyBound a.family m) ∨
    ∃ m, Degree.familyBound {a.family with base := a.family.base ∩
      (a.family.B.basicOpen s : Set ↥a.family.B)ᶜ} m := by
  have hs : s ≠ 0 := by
    intro eq
    rw [eq] at hx
    simpa using hx
  rcases atlasDensePrincipalResidual a ha dense s hs ih with
    ⟨hd,m,t⟩ | ⟨c,eq,_,_,_,m,_,bound⟩
  · exact Or.inl ⟨hd,m,t.sound⟩
  · right
    rw [eq] at bound
    exact ⟨m,bound⟩

end Q473Plus.Effect.Payload.GeometricFamily.Ranked
