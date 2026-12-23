import Mathlib
open Filter
open scoped ENNReal
namespace Q473.CE74.S102501B

noncomputable def volumeAlong (h : ℕ → ℕ) (d step : ℕ) : ℝ≥0∞ :=
  limsup (fun n : ℕ => (d.factorial : ℝ≥0∞) * (h (step * n) : ℝ≥0∞) /
    ((step * n : ℕ) : ℝ≥0∞) ^ d) atTop

theorem big_of_finite_pullback (source pull base : ℕ → ℕ) (d step degree : ℕ)
    (hstep : 0 < step) (hdegree : 0 < degree)
    (hsections : ∀ᶠ m in atTop, step ∣ m → source m ≤ pull m)
    (hbig : 0 < volumeAlong source d step)
    (hfinite : volumeAlong pull d step = (degree : ℝ≥0∞) * volumeAlong base d step) :
    0 < volumeAlong base d step := by
  have hle : volumeAlong source d step ≤ volumeAlong pull d step := by
    unfold volumeAlong
    refine Filter.limsup_le_limsup ?_
    obtain ⟨N, hN⟩ := eventually_atTop.1 hsections
    filter_upwards [eventually_ge_atTop N] with n hn
    have hm : N ≤ step * n := hn.trans (Nat.le_mul_of_pos_left n hstep)
    have hc : (source (step * n) : ℝ≥0∞) ≤ (pull (step * n) : ℝ≥0∞) := by
      exact_mod_cast hN (step * n) hm (dvd_mul_right step n)
    exact ENNReal.div_le_div_right (mul_le_mul_of_nonneg_left hc zero_le) _
  have hp := lt_of_lt_of_le hbig hle
  rw [hfinite] at hp
  by_contra! hz
  rw [nonpos_iff_eq_zero.mp hz, mul_zero] at hp
  exact (lt_irrefl _) hp

end Q473.CE74.S102501B
