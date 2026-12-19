import Mathlib

namespace Q473.Polar

/-- Cauchy-Schwarz over the rational algebra, without extending the
bilinear form to a completion. -/
theorem rational_trace_cauchy {V : Type*} [NormedAddCommGroup V] [Module ℚ V]
    (pair : V →ₗ[ℚ] V →ₗ[ℚ] ℚ) (hsym : ∀ x y, pair x y = pair y x)
    (hnorm : ∀ x, (pair x x : ℝ) = ‖x‖ ^ 2) (x y : V) :
    |(pair x y : ℝ)| ≤ ‖x‖ * ‖y‖ := by
  by_cases hy : y = 0
  · simp [hy]
  have hpos : 0 < pair y y := by
    have h : (0 : ℝ) < (pair y y : ℝ) := by
      rw [hnorm]
      exact pow_pos (norm_pos_iff.mpr hy) _
    exact_mod_cast h
  have hnonneg (z : V) : 0 ≤ pair z z := by
    have h : (0 : ℝ) ≤ (pair z z : ℝ) := by
      rw [hnorm]
      exact sq_nonneg _
    exact_mod_cast h
  have hs : pair x y ^ 2 ≤ pair x x * pair y y := by
    apply sub_nonneg.mp
    apply nonneg_of_mul_nonneg_left _ hpos
    have h := hnonneg ((pair y y) • x - (pair x y) • y)
    simp only [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply,
      smul_eq_mul, hsym y x] at h
    convert h using 1
    ring
  apply le_of_sq_le_sq _ (mul_nonneg (norm_nonneg _) (norm_nonneg _))
  rw [sq_abs, mul_pow, ← hnorm, ← hnorm]
  exact_mod_cast hs

end Q473.Polar
