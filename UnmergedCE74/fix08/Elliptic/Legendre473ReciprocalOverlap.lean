import Legendre473SumPairOpen
import Legendre473BasePoint

namespace Q473.Legendre473

variable {R : Type} [CommRing R]

theorem reciprocal_parameter_overlap (a b c d j k : R)
    (hc : c^2 = a*(a-1)*(a-3)) (hd : d^2 = b*(b-1)*(b-3))
    (hj : (d-c)*j = 1) (hk : cubicDifference a b*k = 1) :
    (b-a)*j = (c+d)*k := by
  have h : (b-a)*cubicDifference a b = (c+d)*(d-c) := by
    unfold cubicDifference
    linear_combination hc - hd
  calc
    (b-a)*j = (b-a)*j*(cubicDifference a b*k) := by rw [hk, mul_one]
    _ = (b-a)*cubicDifference a b*j*k := by ring
    _ = (c+d)*k := by rw [h, mul_assoc (c+d) (d-c) j, hj, mul_one]

theorem reciprocal_coordinates_overlap (a b c d j k e f : R)
    (hc : c^2 = a*(a-1)*(a-3)) (hd : d^2 = b*(b-1)*(b-3))
    (hj : (d-c)*j = 1) (hk : cubicDifference a b*k = 1)
    (he : (1+(4-a-b)*((b-a)*j)^2)*e = 1)
    (hf : (1+(4-a-b)*((c+d)*k)^2)*f = 1) :
    let t := (b-a)*j
    let s := (c+d)*k
    t^2*e = s^2*f ∧
      (t*(a*t^2-(1+(4-a-b)*t^2))-c*t^4)*e^2 =
      s*(a*s^2-(1+(4-a-b)*s^2)-c*s^3)*f^2 := by
  dsimp only
  have ht := reciprocal_parameter_overlap a b c d j k hc hd hj hk
  rw [ht] at he ⊢
  have hef : e = f := by
    calc
      e = e * ((1+(4-a-b)*((c+d)*k)^2)*f) := by rw [hf, mul_one]
      _ = f := by rw [← mul_assoc, mul_comm e, he, one_mul]
  rw [hef]
  exact ⟨rfl, by ring⟩

theorem reciprocal_field_point_overlap {K : Type} [Field K] {x y u v : K}
    (h : y^2 = x*(1-x)*(1-3*x)) (g : v^2 = u*(1-u)*(1-3*u))
    (hxy : x = u ∧ y = v) :
    infinityPoint x y h = infinityPoint u v g := by
  obtain ⟨rfl, rfl⟩ := hxy
  rfl

end Q473.Legendre473
