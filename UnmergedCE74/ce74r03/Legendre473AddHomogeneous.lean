import Legendre473AddShift
import Legendre473AddSecant

namespace Q473.Legendre473
open Q473.Variety.Legendre473

structure WeightedPoint (R : Type*) [CommRing R] where
  a : R
  b : R
  c : R
  equation : c ^ 2 = b * a * (a - b) * (a - 3 * b)

structure RootOrder (R : Type*) [CommRing R] where
  r : R
  s : R
  t : R
  sum : r + s + t = 4
  pair : r*s + r*t + s*t = 3
  prod : r*s*t = 0
  unit : IsUnit ((r-s)*(r-t))

variable {R : Type*} [CommRing R]

def WeightedPoint.translate (p : WeightedPoint R) (k : RootOrder R) : WeightedPoint R where
  a := shiftXNum k.r k.s k.t p.a p.b
  b := shiftDen k.r p.a p.b
  c := shiftYNum k.r k.s k.t p.c
  equation := by
    have hf (a b : R) : b*(a-k.r*b)*(a-k.s*b)*(a-k.t*b) = b*a*(a-b)*(a-3*b) := by
      linear_combination -a^2*b^2*k.sum + a*b^3*k.pair - b^4*k.prod
    rw [← hf]
    apply shift_curve
    rw [hf, p.equation]

theorem WeightedPoint.translate_coprime (p : WeightedPoint R) (k : RootOrder R)
    (h : IsCoprime p.a p.b) : IsCoprime (p.translate k).a (p.translate k).b := by
  obtain ⟨u, v, huv⟩ := h
  obtain ⟨w, hw⟩ := k.unit.exists_right_inv
  refine ⟨(u*k.r+v)*w, u-(u*k.r+v)*w*k.r, ?_⟩
  simp only [translate, shiftXNum, shiftDen]
  linear_combination huv + (u*k.r+v)*p.b*hw

def WeightedPoint.ofFinite (x y : R) (h : y^2 = x*(x-1)*(x-3)) : WeightedPoint R :=
  ⟨x, 1, y, by simpa only [one_mul, mul_one] using h⟩

def WeightedPoint.ofReciprocal (u v : R) (h : v^2 = u*(1-u)*(1-3*u)) : WeightedPoint R :=
  ⟨1, u, v, by simpa only [mul_one] using h⟩

theorem WeightedPoint.normalize (p : WeightedPoint R) (d : R) (hd : p.b*d = 1) :
    (p.c*d^2)^2 = p.a*d*(p.a*d-1)*(p.a*d-3) := by
  calc
    _ = (p.b*d)*(p.a*d)*(p.a*d-p.b*d)*(p.a*d-3*(p.b*d)) := by
      rw [mul_pow, p.equation]
      ring
    _ = _ := by rw [hd, one_mul, mul_one]

end Q473.Legendre473
