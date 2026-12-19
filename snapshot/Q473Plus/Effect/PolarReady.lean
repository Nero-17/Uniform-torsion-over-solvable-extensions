import Mathlib.Tactic

namespace Q473Plus.Geometry

theorem principal_of_hilbert_rr (N a degree : ℕ) (chi : ℤ)
    (level : 0 < N)
    (hilbert : ∀ᶠ t : ℕ in Filter.atTop,
      ((2 : ℤ) * N * t)^a * chi = (2 * (N : ℤ) * t)^a)
    (rr : (degree : ℤ) = chi ^ 2) :
    chi = 1 ∧ degree = 1 := by
  obtain ⟨t, ht, h⟩ := ((Filter.eventually_gt_atTop (0 : ℕ)).and hilbert).exists
  have hc : chi = 1 := by
    apply mul_left_cancel₀ (show ((2 : ℤ) * N * t)^a ≠ 0 by positivity)
    simpa only [mul_one] using h
  refine ⟨hc, ?_⟩
  rw [hc, one_pow] at rr
  exact_mod_cast rr

end Q473Plus.Geometry

