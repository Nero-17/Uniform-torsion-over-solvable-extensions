import Mathlib

namespace Q473.L1466

theorem last_minimum (m r : ℕ) (P : ℝ) (L : ℕ → ℝ)
    (hr : 1 ≤ r) (rank_bound : r ≤ 4 * m ^ 2) (hp : 1 ≤ P)
    (unit_bound : L 1 ≤ Real.sqrt (2 * (m : ℝ)))
    (step : ∀ i, 1 ≤ i → i < r →
      L (i + 1) ≤ P ^ 2 * max (L i) (Real.sqrt (2 * (m : ℝ)))) :
    (∀ j, 1 ≤ j → j ≤ r →
      L j ≤ Real.sqrt (2 * (m : ℝ)) * P ^ (2 * (j - 1))) ∧
    L r ≤ Real.sqrt (2 * (m : ℝ)) * P ^ (2 * (4 * m ^ 2 - 1)) := by
  let B := Real.sqrt (2 * (m : ℝ))
  have hb : 0 ≤ B := Real.sqrt_nonneg _
  have aux : ∀ n : ℕ, n + 1 ≤ r → L (n + 1) ≤ B * P ^ (2 * n) := by
    intro n
    induction n with
    | zero => intro _; simpa [B] using unit_bound
    | succ n ih =>
      intro hn
      have hmax : max (L (n + 1)) B ≤ B * P ^ (2 * n) :=
        max_le (ih (by omega)) (le_mul_of_one_le_right hb (one_le_pow₀ hp))
      calc
        _ ≤ P ^ 2 * max (L (n + 1)) B := step (n + 1) (by omega) (by omega)
        _ ≤ P ^ 2 * (B * P ^ (2 * n)) := mul_le_mul_of_nonneg_left hmax (sq_nonneg _)
        _ = B * P ^ (2 * (n + 1)) := by rw [Nat.mul_succ, pow_add]; ring
  have bound : ∀ j, 1 ≤ j → j ≤ r → L j ≤ B * P ^ (2 * (j - 1)) := by
    intro j hj hjr
    simpa only [Nat.sub_add_cancel hj] using aux (j - 1) (by omega)
  exact ⟨bound, (bound r hr le_rfl).trans
    (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hp
      (Nat.mul_le_mul_left 2 (Nat.sub_le_sub_right rank_bound 1))) hb)⟩

end Q473.L1466
