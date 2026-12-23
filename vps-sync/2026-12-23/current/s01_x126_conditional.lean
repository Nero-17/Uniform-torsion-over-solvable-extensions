import Mathlib

namespace Q473Plus.Surface126

/-- The constant error on one progression cannot offset a positive
slope excess as the powers of two grow without bound. -/
theorem slope_le (e : ℕ → ℝ) (s H nℓ : ℝ) (q N : ℕ) (hq : 0 < q)
    (step : ∀ h : ℕ, N ≤ h →
      e (h + q) - e h = ((2 : ℝ)^q - 1) * s * 2^h)
    (bound : ∀ h : ℕ, e h ≤ H * nℓ * 2^h) :
    s ≤ H * nℓ := by
  have fixed (k : ℕ) :
      e (N + k*q) - s * 2^(N + k*q) = e N - s * 2^N := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Nat.succ_mul, ← Nat.add_assoc, pow_add (2 : ℝ) (N + k*q) q]
      linear_combination ih + step (N + k*q) (Nat.le_add_right N (k*q))
  by_contra! hs
  have hd : 0 < s - H * nℓ := sub_pos.mpr hs
  obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt
    ((s * 2^N - e N) / (s - H * nℓ)) (show (1 : ℝ) < 2 by norm_num)
  have hkq : k ≤ k*q := Nat.le_mul_of_pos_right k hq
  have hpow : (2 : ℝ)^k ≤ 2^(N + k*q) :=
    pow_le_pow_right₀ (by norm_num) (by omega)
  have hlt := (div_lt_iff₀ hd).mp (lt_of_lt_of_le hk hpow)
  linarith only [hlt, fixed k, bound (N + k*q)]

end Q473Plus.Surface126
