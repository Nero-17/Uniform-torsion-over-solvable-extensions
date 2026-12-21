import Legendre473InversePrincipalCover
import Legendre473TranslatePointEval

namespace Q473.Legendre473
open scoped Classical
variable {K : Type} [Field K] [Algebra ℚ K] [CharZero K]

theorem translated_double_origin_cubic (h : (0 : K)^2 = 0*(1-0)*(1-3*0)) :
    let p := translatedInfinityFinite (0 : K) 0 h
    let d := cubicDifference p.val.1 p.val.1
    let s := p.val.2 + p.val.2
    d = 3 ∧ s = 0 ∧ IsUnit (d * (d^2 + (4-p.val.1-p.val.1)*s^2)) ∧
      (d^2 + (4-p.val.1-p.val.1)*s^2) * d⁻¹^2 = 1 := by
  norm_num [translatedInfinityFinite, cubicDifference, isUnit_iff_ne_zero]

theorem cubic_sum_zero_same_x (a b c d k : K)
    (hc : c^2 = a*(a-1)*(a-3)) (hd : d^2 = b*(b-1)*(b-3))
    (hk : cubicDifference a b * k = 1) (hs : c+d = 0) : a = b := by
  have hx : (a-b)*cubicDifference a b = (c-d)*(c+d) := by
    unfold cubicDifference
    linear_combination hd - hc
  apply sub_eq_zero.mp
  calc
    a-b = (a-b)*(cubicDifference a b*k) := by rw [hk, mul_one]
    _ = 0 := by rw [← mul_assoc, hx, hs, mul_zero, zero_mul]

end Q473.Legendre473
