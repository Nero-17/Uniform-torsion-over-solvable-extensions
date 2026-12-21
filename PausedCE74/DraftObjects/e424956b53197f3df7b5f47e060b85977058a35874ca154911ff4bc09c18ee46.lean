import Mathlib

namespace Q473Plus.Lie

theorem residual_correction_linear_bounds
    (s : ℤ) (hs : 0 ≤ s)
    (residual correction : ℕ → ℤ → Prop)
    (initial : residual 0 (10 * s))
    (step : ∀ j r, 10 * s ≤ r → residual j r →
      correction j (r - s) ∧ residual (j + 1) (min (r + 4 * s) (2 * r - 2 * s))) :
    ∀ j : ℕ, residual j ((10 + 4 * (j : ℤ)) * s) ∧
      correction j ((9 + 4 * (j : ℤ)) * s) := by
  have lower (j : ℕ) : 10 * s ≤ (10 + 4 * (j : ℤ)) * s := by
    apply mul_le_mul_of_nonneg_right _ hs
    omega
  have allSteps (j : ℕ) : residual j ((10 + 4 * (j : ℤ)) * s) := by
    induction j with
    | zero => simpa using initial
    | succ j ih =>
      have nextBound := (step j _ (lower j) ih).2
      have small : (10 + 4 * (j : ℤ)) * s + 4 * s ≤
          2 * ((10 + 4 * (j : ℤ)) * s) - 2 * s := by
        linarith only [lower j, hs]
      rw [min_eq_left small] at nextBound
      have shift : (10 + 4 * ((j.succ : ℕ) : ℤ)) * s =
          (10 + 4 * (j : ℤ)) * s + 4 * s := by
        push_cast
        ring
      rw [shift]
      exact nextBound
  intro j
  refine ⟨allSteps j, ?_⟩
  rw [show (9 + 4 * (j : ℤ)) * s = (10 + 4 * (j : ℤ)) * s - s by ring]
  exact (step j _ (lower j) (allSteps j)).1

end Q473Plus.Lie
