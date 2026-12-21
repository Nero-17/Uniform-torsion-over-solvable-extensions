import GeometricImageNative58
namespace Q473Plus.Lie.Grid.Model
open Q473.Main Q473.Variety Q473.PrimeBridge Q473.DepthBridge

variable {K : Type} [Field K] [NumberField K]
    (B : AbelianVariety (AlgebraicClosure K)) {G : Type} [Group G]
local notation "T" => CMBasePoint (AlgebraicClosure K)
local notation "P" => B.sections T

noncomputable def ground_action62 (u : G → GroundMap B B)
    (one : ∀ x, (u 1).app T x = x)
    (mul : ∀ g h x, (u (g*h)).app T x = (u g).app T ((u h).app T x)) :
    G →* (AddMonoid.End P)ˣ where
  toFun g := {
    val := (u g).app T
    inv := (u g⁻¹).app T
    val_inv := by
      apply AddMonoidHom.ext
      intro x
      change (u g).app T ((u g⁻¹).app T x) = x
      rw [← mul, mul_inv_cancel, one]
    inv_val := by
      apply AddMonoidHom.ext
      intro x
      change (u g⁻¹).app T ((u g).app T x) = x
      rw [← mul, inv_mul_cancel, one] }
  map_one' := by
    apply Units.ext
    apply AddMonoidHom.ext
    exact one
  map_mul' g h := by
    apply Units.ext
    apply AddMonoidHom.ext
    exact mul g h

theorem ground_image62 (comparison : ComplexComparisonAll)
    (u : G → GroundMap B B)
    (one : ∀ x, (u 1).app T x = x)
    (mul : ∀ g h x, (u (g*h)).app T x = (u g).app T ((u h).app T x))
    (period : ∀ g : G, ∃ n : ℕ, 0 < n ∧ ∀ x, (u (g^n)).app T x = x) :
    Finite (ground_action62 B u one mul).range ∧
      (ground_action62 B u one mul).ker.index ≤ 3 ^ ((2*B.dim)*(2*B.dim)) := by
  let ρ := ground_action62 B u one mul
  have torsion (g : ρ.range) : IsOfFinOrder g := by
    obtain ⟨h,hh⟩ := g.property
    obtain ⟨n,hn,he⟩ := period h
    refine isOfFinOrder_iff_pow_eq_one.mpr ⟨n,hn,?_⟩
    apply Subtype.ext
    change g.val ^ n = 1
    rw [← hh, ← map_pow]
    apply Units.ext
    apply AddMonoidHom.ext
    exact he
  have alg (g : ρ.range) : ∃ f : GroundMap B B, ∀ x, f.app T x = g.val.val x := by
    obtain ⟨h,hh⟩ := g.property
    refine ⟨u h, ?_⟩
    intro x
    rw [← hh]
    rfl
  obtain ⟨finite, bound⟩ := geometric_torsion62 B comparison ρ.range torsion alg
  have he : ρ.ker.index = Nat.card ρ.range :=
    Nat.card_congr (QuotientGroup.quotientKerEquivRange ρ).toEquiv
  exact ⟨finite,he.trans_le bound⟩

#print axioms ground_image62
end Q473Plus.Lie.Grid.Model
