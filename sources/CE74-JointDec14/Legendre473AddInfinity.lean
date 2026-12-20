import Mathlib

namespace Q473.Legendre473

section
variable {R : Type*} [CommRing R]

/-- Near the translating point the reciprocal chart avoids division by x-r. -/
theorem translate_reciprocal_equation (r s t x y d : R)
    (h : y ^ 2 = (x - r) * (x - s) * (x - t))
    (hd : (r * (x - r) + (r - s) * (r - t)) * d = 1) :
    (-(r - s) * (r - t) * y * d ^ 2) ^ 2 =
      ((x - r) * d) * (1 - r * ((x - r) * d)) *
        (1 - s * ((x - r) * d)) * (1 - t * ((x - r) * d)) := by
  have hr : 1 - r * ((x - r) * d) = (r - s) * (r - t) * d := by
    linear_combination -hd
  have hs : 1 - s * ((x - r) * d) = (r - s) * (x - t) * d := by
    linear_combination -hd
  have ht : 1 - t * ((x - r) * d) = (r - t) * (x - s) * d := by
    linear_combination -hd
  rw [hr, hs, ht, mul_pow, mul_pow, h]
  ring

theorem translate_reciprocal_overlap (r s t x y d e : R)
    (hd : (r * (x - r) + (r - s) * (r - t)) * d = 1)
    (he : (x - r) * e = 1) :
    (r + (r - s) * (r - t) * e) * ((x - r) * d) = 1 ∧
      (-(r - s) * (r - t) * y * e ^ 2) * ((x - r) * d) ^ 2 =
        -(r - s) * (r - t) * y * d ^ 2 := by
  constructor
  · linear_combination hd + (r - s) * (r - t) * d * he
  · linear_combination -(r - s) * (r - t) * y * d ^ 2 * ((x - r) * e + 1) * he

theorem translate_chart_cover {K : Type*} [Field K] (r s t x : K)
    (hrs : r ≠ s) (hrt : r ≠ t) :
    x - r ≠ 0 ∨ r * (x - r) + (r - s) * (r - t) ≠ 0 := by
  by_cases hx : x - r = 0
  · right
    rw [hx, mul_zero, zero_add]
    exact mul_ne_zero (sub_ne_zero.mpr hrs) (sub_ne_zero.mpr hrt)
  · exact Or.inl hx

end
end Q473.Legendre473
