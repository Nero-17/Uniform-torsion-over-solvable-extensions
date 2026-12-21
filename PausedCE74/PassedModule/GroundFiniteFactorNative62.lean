import GroundActionNative62
namespace Q473Plus.Lie.Grid.Model
open Q473.Main Q473.Variety Q473.PrimeBridge Q473.DepthBridge

variable {K : Type} [Field K] [NumberField K]
    (B : AbelianVariety (AlgebraicClosure K)) {G H : Type} [Group G] [Group H]
local notation "T" => CMBasePoint (AlgebraicClosure K)

theorem ground_finite_factor62 [Finite H] (comparison : ComplexComparisonAll)
    (q : G →* H) (u : H → GroundMap B B)
    (one : ∀ x, (u 1).app T x = x)
    (mul : ∀ g h x, (u (g*h)).app T x = (u g).app T ((u h).app T x)) :
    ((ground_action62 B u one mul).comp q).ker.index ≤ 3 ^ ((2*B.dim)*(2*B.dim)) := by
  let ρ := (ground_action62 B u one mul).comp q
  let lift : H → (AddMonoid.End (B.sections T))ˣ := ground_action62 B u one mul
  have inc : Set.range (fun g => ρ g) ⊆ Set.range lift := by
    rintro _ ⟨g,rfl⟩
    exact ⟨q g,rfl⟩
  letI : Finite ρ.range := Set.finite_coe_iff.mpr ((Set.finite_range lift).subset inc)
  exact geometric_index58 B comparison ρ (fun g => u (q g)) (fun _ _ => rfl)

#print axioms ground_finite_factor62
end Q473Plus.Lie.Grid.Model
