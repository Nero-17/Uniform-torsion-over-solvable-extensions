import MetricInjective

namespace Q473Plus.Effect.RankTables
open Module

theorem fixed_pair_restriction {R V U : Type} [Ring R] [StarRing R]
    [AddCommGroup V] [Module ℚ V] [Module R V]
    [NormedAddCommGroup U] [InnerProductSpace ℝ U] {n : ℕ}
    (Λ : AddSubgroup V) (basis : Λ ≃ₗ[ℤ] (Fin n → ℤ))
    (w : Basis (Fin n) ℝ U) (i : V →+ U) (inj : Function.Injective i)
    (matchBasis : ∀ j, i (basis.symm (Pi.single j 1)).val = w j)
    (a : R →+* Module.End ℝ U) (comm : ∀ (z : R) v, i (z • v) = a z (i v))
    (b : V →ₗ[ℚ] Dual ℚ V) (ψ : U →ₗ[ℝ] Dual ℝ U) (J : U →ₗ[ℝ] U)
    (metric : ∀ x y, inner ℝ x y = ψ (J x) y)
    (skew : ∀ x y, ψ x y = -ψ y x)
    (pairAdj : ∀ z x y, ψ (a z x) y = ψ x (a (star z) y))
    (restriction : ∀ x y, ψ (i x) (i y) = (b x y : ℝ)) :
    Function.Injective b ∧ ∀ (z : R) x y, b (z • x) y = b x (star z • y) := by
  constructor
  · intro x y eq
    have hp : ψ (i x) = ψ (i y) := by
      apply w.ext
      intro j
      rw [← matchBasis j, restriction, restriction, eq]
    have zero : ψ (i x - i y) = 0 := by rw [map_sub, hp, sub_self]
    apply inj
    apply sub_eq_zero.mp
    by_contra ne
    have pos := real_inner_self_pos.mpr ne
    rw [metric, skew, zero, LinearMap.zero_apply, neg_zero] at pos
    exact lt_irrefl _ pos
  · intro z x y
    have h : (b (z • x) y : ℝ) = (b x (star z • y) : ℝ) := by
      rw [← restriction, ← restriction, comm, comm, pairAdj]
    exact_mod_cast h

end Q473Plus.Effect.RankTables

