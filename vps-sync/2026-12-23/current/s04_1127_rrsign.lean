import Mathlib

namespace Q473.CE74.RRSign1127
open Polynomial

theorem graph_polynomial (P : ℚ[X]) (a N threshold : ℕ)
    (rr : ∀ t : ℕ, threshold ≤ t →
      0 ≤ P.eval (t : ℚ) ∧
      P.eval (t : ℚ) ^ 2 = (3 * (2 * (N : ℚ) * t) ^ 2) ^ (2 * a)) :
    P = C ((3 : ℚ) ^ a) * (C (2 * (N : ℚ)) * X) ^ (2 * a) := by
  have tail : ∀ t : ℕ, threshold ≤ t →
      P.eval (t : ℚ) = (3 : ℚ) ^ a * (2 * (N : ℚ) * t) ^ (2 * a) := by
    intro t ht
    obtain ⟨hn, hs⟩ := rr t ht
    have sq : P.eval (t : ℚ) ^ 2 =
        ((3 : ℚ) ^ a * (2 * (N : ℚ) * t) ^ (2 * a)) ^ 2 := by
      rw [hs, mul_pow 3, mul_pow ((3 : ℚ) ^ a), ← pow_mul, ← pow_mul, ← pow_mul]
      ring
    have pos : 0 ≤ (3 : ℚ) ^ a * (2 * (N : ℚ) * t) ^ (2 * a) := by positivity
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp sq with eq | eq
    · exact eq
    · linarith
  apply Polynomial.eq_of_infinite_eval_eq
  let j : ℕ → ℚ := fun k => ((threshold + k : ℕ) : ℚ)
  have inj : Function.Injective j := by
    intro k l h
    change ((threshold + k : ℕ) : ℚ) = ((threshold + l : ℕ) : ℚ) at h
    exact Nat.add_left_cancel (Nat.cast_injective h)
  apply (Set.infinite_range_of_injective inj).mono
  rintro _ ⟨k, rfl⟩
  change P.eval (j k) = Polynomial.eval (j k) _
  simp only [eval_mul, eval_C, eval_pow, eval_X]
  exact tail (threshold + k) (Nat.le_add_right _ _)

end Q473.CE74.RRSign1127
