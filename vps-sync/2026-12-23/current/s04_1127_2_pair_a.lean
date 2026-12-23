import Mathlib

namespace Q473.CE74.Hilbert1127

/-- On one principally polarised fibre, chiA and chiTheta evaluate
Euler characteristics at multiples of the same theta class.
The divisor sequence is twisted by k Theta before taking chi. -/
theorem group_and_theta (a N : ℕ) (chiA chiTheta : ℤ → ℤ)
    (rr : ∀ k : ℤ, chiA k = k ^ a)
    (divisor : ∀ k : ℤ, chiA k = chiA (k - 1) + chiTheta k)
    (t : ℤ) :
    chiA (2 * (N : ℤ) * t) = (2 * (N : ℤ) * t) ^ a ∧
    chiTheta (2 * (N : ℤ) * t) =
      (2 * (N : ℤ) * t) ^ a - (2 * (N : ℤ) * t - 1) ^ a := by
  refine ⟨rr _, ?_⟩
  have h := divisor (2 * (N : ℤ) * t)
  rw [rr, rr] at h
  exact eq_sub_iff_add_eq.mpr ((add_comm _ _).trans h.symm)

end Q473.CE74.Hilbert1127
