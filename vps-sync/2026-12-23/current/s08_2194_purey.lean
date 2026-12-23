import Mathlib

namespace Q473.PureY2194
open PowerSeries Finset

/-- Formal exponential of a rational multiple of Y. -/
noncomputable def series (a : ℚ) : PowerSeries ℚ :=
  PowerSeries.mk fun k => a ^ k / (k.factorial : ℚ)

theorem convolution (a b : ℚ) : series a * series b = series (a+b) := by
  ext n
  rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  simp only [series, PowerSeries.coeff_mk]
  rw [add_pow, Finset.sum_div]
  refine Finset.sum_congr rfl ?_
  intro k hk
  have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  have eq : (n.choose k : ℚ) * (k.factorial : ℚ) * ((n-k).factorial : ℚ) =
      (n.factorial : ℚ) := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial hkn
  have hk0 : (k.factorial : ℚ) ≠ 0 := by positivity
  have hd0 : ((n-k).factorial : ℚ) ≠ 0 := by positivity
  have hn0 : (n.factorial : ℚ) ≠ 0 := by positivity
  field_simp
  rw [← eq]
  ring

/-- Killing X leaves precisely the four series below, in their original order. -/
theorem pureY (n : ℕ) (hn : 0 < n) :
    PowerSeries.coeff n (series 0 * series 1 * series (-0) * series (-1)) = 0 := by
  rw [convolution, convolution, convolution]
  simp [series, zero_pow hn.ne']

#print axioms pureY
end Q473.PureY2194
