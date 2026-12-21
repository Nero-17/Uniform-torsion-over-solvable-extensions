import Legendre473SumPairOpen

namespace Q473.Legendre473

theorem reciprocal_cubic_identity {R : Type} [CommRing R]
    (a b c d t : R) (hc : c^2 = a*(a-1)*(a-3))
    (hs : t*(d-c) = b-a) (hd : t*cubicDifference a b = c+d) :
    let n := 1 + (4-a-b)*t^2
    (a*t^2-n-c*t^3)^2 = n*(n-t^2)*(n-3*t^2) := by
  unfold cubicDifference at hd
  dsimp only
  linear_combination t^6 * hc - (1+(4-a-b)*t^2-a*t^2)*t^2 * hs -
    (1+(4-a-b)*t^2-a*t^2)*t^3 * hd

theorem reciprocal_chart_equation {R : Type} [CommRing R]
    (a b c d t j : R) (hc : c^2 = a*(a-1)*(a-3))
    (hs : t*(d-c) = b-a) (hd : t*cubicDifference a b = c+d)
    (hj : (1+(4-a-b)*t^2)*j = 1) :
    let n := 1+(4-a-b)*t^2
    let x := t^2*j
    let y := t*(a*t^2-n-c*t^3)*j^2
    y^2 = x*(1-x)*(1-3*x) := by
  have he := reciprocal_cubic_identity a b c d t hc hs hd
  dsimp only at he ⊢
  rw [mul_pow, mul_pow t, he]
  have h : (1+(4-a-b)*t^2)*j^2 = j := by
    rw [pow_two j, ← mul_assoc, hj, one_mul]
  have h₁ : (1+(4-a-b)*t^2-t^2)*j = 1-t^2*j := by rw [sub_mul, hj]
  have h₃ : (1+(4-a-b)*t^2-3*t^2)*j = 1-3*(t^2*j) := by
    rw [sub_mul, hj, mul_assoc]
  rw [← h₁, ← h₃]
  linear_combination (t^2*(1+(4-a-b)*t^2-t^2)*(1+(4-a-b)*t^2-3*t^2)*j^2) * h

end Q473.Legendre473
