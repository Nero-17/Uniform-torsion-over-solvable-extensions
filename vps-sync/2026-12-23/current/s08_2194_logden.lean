import Mathlib

namespace Q473.LogDen2194

theorem joint_loss (p : ℕ) [Fact p.Prime] {k j : ℕ} (hk : 0 < k)
    (lengths : Fin k → ℕ) (hne : ∀ i, 0 < lengths i)
    (hs : ∑ i, lengths i = j) :
    1 ≤ k ∧ k ≤ j ∧
      -(2 * (j : ℤ)) ≤ padicValRat p (1 / ((k : ℚ) * (j : ℚ))) := by
  have hkj : k ≤ j := by
    calc
      k = ∑ _i : Fin k, (1 : ℕ) := by simp
      _ ≤ ∑ i, lengths i := Finset.sum_le_sum fun i _ => hne i
      _ = j := hs
  refine ⟨hk, hkj, ?_⟩
  have hj : 0 < j := hk.trans_le hkj
  have bound (n : ℕ) : padicValRat p (n : ℚ) ≤ (n : ℤ) := by
    rw [padicValRat.of_nat]
    exact_mod_cast (padicValNat_le_nat_log (p := p) n).trans (Nat.log_le_self p n)
  rw [one_div, padicValRat.inv, padicValRat.mul (by positivity : (k : ℚ) ≠ 0)
    (by positivity : (j : ℚ) ≠ 0)]
  have h₁ := bound k
  have h₂ := bound j
  omega

end Q473.LogDen2194
