import Mathlib

namespace Q473.X80

theorem log_normalize (p r n : ℕ) (hp : p.Prime) (hr : n ≤ r)
    (_hn : 3 ≤ n) (w : ℕ → ℕ) (_hw : ∀ h, w h = 0 ∨ w h = 1) :
    ∀ h : ℕ, let m := 2 * r * 2 ^ h
             let c := 2 * n - 2
             c ≤ m ∧
               Real.logb (p : ℝ) ((p ^ (m - c + w h) : ℕ) : ℝ) - m + c = w h ∧
               Real.logb (p : ℝ) ((p ^ m : ℕ) : ℝ) - m = 0 := by
  have hp' : (1 : ℝ) < p := by exact_mod_cast hp.one_lt
  have hl : Real.log (p : ℝ) ≠ 0 := ne_of_gt (Real.log_pos hp')
  have power (k : ℕ) : Real.logb (p : ℝ) ((p ^ k : ℕ) : ℝ) = k := by
    unfold Real.logb
    rw [Nat.cast_pow, Real.log_pow, mul_div_cancel_right₀ _ hl]
  intro h
  dsimp only
  have hb : 2 * n - 2 ≤ 2 * r * 2 ^ h := by
    have h1 : 1 ≤ (2 : ℕ) ^ h := Nat.succ_le_of_lt (by positivity)
    have h2 := Nat.mul_le_mul_left (2 * r) h1
    omega
  refine ⟨hb, ?_, ?_⟩
  · rw [power, Nat.cast_add, Nat.cast_sub hb]
    ring
  · rw [power, sub_self]

#print axioms log_normalize
end Q473.X80
