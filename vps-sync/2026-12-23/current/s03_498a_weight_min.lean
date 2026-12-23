import Mathlib

namespace Q473.Weight498A

theorem weight_min {p n t : ℕ} [Fact p.Prime] (hn : 3 ≤ n) (ht : 0 < t)
    (i j : Fin n) (_hij : i ≠ j) (z : ℚ_[p])
    (hz : z = 0 ∨ 2 * (t : ℤ) ≤ (n : ℤ) * z.valuation + j.val - i.val) :
    ∃ q : ℕ, IsLeast {r : ℕ | 2 * (t : ℤ) ≤ (n : ℤ) * r + j.val - i.val} q ∧
      (n : ℤ) * q + j.val - i.val < 2 * (t : ℤ) + n ∧
      ∃ u : ℤ_[p], z = (p : ℚ_[p]) ^ q * (u : ℚ_[p]) := by
  classical
  let P := fun r : ℕ => 2 * (t : ℤ) ≤ (n : ℤ) * r + j.val - i.val
  have hn' : (1 : ℤ) ≤ n := by omega
  have ex : ∃ r, P r := by
    refine ⟨2 * t + i.val, ?_⟩
    unfold P
    have h := mul_le_mul_of_nonneg_right hn' (Int.natCast_nonneg (2 * t + i.val))
    rw [one_mul] at h
    omega
  let q := Nat.find ex
  have hq : IsLeast {r : ℕ | P r} q :=
    ⟨Nat.find_spec ex, fun _ h => Nat.find_min' ex h⟩
  have upper : (n : ℤ) * q + j.val - i.val < 2 * (t : ℤ) + n := by
    by_cases h : q = 0
    · rw [h, Nat.cast_zero, mul_zero]
      omega
    · have hprev : ¬ P (q - 1) := fun hp => (show ¬ q ≤ q - 1 by omega) (hq.2 hp)
      unfold P at hprev
      rw [Nat.cast_sub (by omega : 1 ≤ q), Nat.cast_one, mul_sub, mul_one] at hprev
      omega
  refine ⟨q, hq, upper, ?_⟩
  by_cases h : z = 0
  · exact ⟨0, by simp [h]⟩
  have hv := hz.resolve_left h
  have he : (q : ℤ) ≤ z.valuation := by
    by_contra! hl
    have hmul := mul_le_mul_of_nonneg_left (show z.valuation ≤ (q : ℤ) - 1 by omega)
      (Int.natCast_nonneg n)
    rw [mul_sub, mul_one] at hmul
    omega
  have pn : (p : ℚ_[p]) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  have bound : ‖z / (p : ℚ_[p]) ^ q‖ ≤ 1 := by
    rw [norm_div, div_le_one (norm_pos_iff.mpr (pow_ne_zero q pn)), ← zpow_natCast,
      Padic.norm_eq_zpow_neg_valuation h,
      Padic.norm_eq_zpow_neg_valuation (zpow_ne_zero _ pn),
      Padic.valuation_zpow, Padic.valuation_p, mul_one,
      zpow_le_zpow_iff_right₀ (by exact_mod_cast (Fact.out : p.Prime).one_lt :
        (1 : ℝ) < p)]
    exact neg_le_neg he
  refine ⟨⟨z / (p : ℚ_[p]) ^ q, bound⟩, ?_⟩
  change z = (p : ℚ_[p]) ^ q * (z / (p : ℚ_[p]) ^ q)
  exact (mul_div_cancel₀ z (pow_ne_zero q pn)).symm

end Q473.Weight498A
