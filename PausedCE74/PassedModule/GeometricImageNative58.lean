import GeometricOrderNative58
namespace Q473Plus.Lie.Grid.Model
open Q473.Main Q473.Variety Q473.PrimeBridge Q473.DepthBridge

variable {K : Type} [Field K] [NumberField K]
    (B : AbelianVariety (AlgebraicClosure K))
    {G : Type} [Group G]

theorem geometric_image58 (comparison : ComplexComparisonAll)
    (ρ : G →* (AddMonoid.End (B.sections (CMBasePoint (AlgebraicClosure K))))ˣ)
    [Finite ρ.range]
    (u : G → GroundMap B B)
    (realize : ∀ g x, (u g).app (CMBasePoint (AlgebraicClosure K)) x = (ρ g).val x) :
    Nat.card ρ.range ≤ 3 ^ ((2*B.dim)*(2*B.dim)) := by
  apply geometric_order58 B comparison ρ.range
  intro g
  obtain ⟨h,hh⟩ := g.property
  refine ⟨u h, ?_⟩
  intro x
  rw [realize, hh]

theorem geometric_index58 (comparison : ComplexComparisonAll)
    (ρ : G →* (AddMonoid.End (B.sections (CMBasePoint (AlgebraicClosure K))))ˣ)
    [Finite ρ.range]
    (u : G → GroundMap B B)
    (realize : ∀ g x, (u g).app (CMBasePoint (AlgebraicClosure K)) x = (ρ g).val x) :
    ρ.ker.index ≤ 3 ^ ((2*B.dim)*(2*B.dim)) := by
  have he : ρ.ker.index = Nat.card ρ.range :=
    Nat.card_congr (QuotientGroup.quotientKerEquivRange ρ).toEquiv
  exact he.trans_le (geometric_image58 B comparison ρ u realize)

#print axioms geometric_index58
end Q473Plus.Lie.Grid.Model
