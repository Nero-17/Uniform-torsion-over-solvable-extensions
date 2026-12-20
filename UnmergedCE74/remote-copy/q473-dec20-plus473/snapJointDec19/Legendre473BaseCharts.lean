import Mathlib

namespace Q473Plus.Lie

variable {K : Type*} [Field K]

theorem legendre473_chart_inverse (x y : K) (hx : x ≠ 0) :
    1 / (1 / x) = x ∧ (y / x ^ 2) / (1 / x) ^ 2 = y := by
  constructor
  · simp
  · field_simp

theorem legendre473_chart_forward (x y : K) (hx : x ≠ 0)
    (h : y ^ 2 = x ^ 3 - 4 * x ^ 2 + 3 * x) :
    (y / x ^ 2) ^ 2 = (1 / x) * (1 - 1 / x) * (1 - 3 * (1 / x)) := by
  rw [div_pow, h]
  field_simp
  <;> ring

theorem legendre473_chart_backward (u v : K) (hu : u ≠ 0)
    (h : v ^ 2 = u * (1 - u) * (1 - 3 * u)) :
    (v / u ^ 2) ^ 2 = (1 / u) ^ 3 - 4 * (1 / u) ^ 2 + 3 * (1 / u) := by
  rw [div_pow, h]
  field_simp
  <;> ring

end Q473Plus.Lie
