import Mathlib

namespace Q473.Variety.Legendre473

variable {R : Type*} [CommRing R]

def shiftDen (r a b : R) : R := a - r * b

def shiftXNum (r s t a b : R) : R :=
  r * shiftDen r a b + (r - s) * (r - t) * b

def shiftYNum (r s t c : R) : R := -((r - s) * (r - t)) * c

/-- Output coordinates are X/D and Y/D² wherever D is invertible. -/
theorem shift_curve (r s t a b c : R)
    (h : c ^ 2 = b * (a - r * b) * (a - s * b) * (a - t * b)) :
    shiftYNum r s t c ^ 2 =
      shiftDen r a b * (shiftXNum r s t a b - r * shiftDen r a b) *
        (shiftXNum r s t a b - s * shiftDen r a b) *
        (shiftXNum r s t a b - t * shiftDen r a b) := by
  unfold shiftYNum shiftXNum shiftDen
  rw [mul_pow, h]
  ring

theorem shift_affine (r s t x y : R)
    (h : y ^ 2 = (x - r) * (x - s) * (x - t)) :
    shiftYNum r s t y ^ 2 =
      (x - r) * (shiftXNum r s t x 1 - r * (x - r)) *
        (shiftXNum r s t x 1 - s * (x - r)) *
        (shiftXNum r s t x 1 - t * (x - r)) := by
  simpa only [shiftDen, mul_one] using
    shift_curve r s t x 1 y (by simpa only [one_mul, mul_one] using h)

theorem shift_infinity (r s t u v : R)
    (h : v ^ 2 = u * (1 - r * u) * (1 - s * u) * (1 - t * u)) :
    shiftYNum r s t v ^ 2 =
      (1 - r * u) * (shiftXNum r s t 1 u - r * (1 - r * u)) *
        (shiftXNum r s t 1 u - s * (1 - r * u)) *
        (shiftXNum r s t 1 u - t * (1 - r * u)) :=
  shift_curve r s t 1 u v h

theorem shift_overlap (r s t x y u v : R) (hx : x * u = 1) (hy : v = y * u ^ 2) :
    1 - r * u = (x - r) * u ∧
    shiftXNum r s t 1 u = shiftXNum r s t x 1 * u ∧
    shiftYNum r s t v = shiftYNum r s t y * u ^ 2 := by
  have hd : 1 - r * u = (x - r) * u := by rw [sub_mul, hx]
  refine ⟨hd, ?_, ?_⟩
  · unfold shiftXNum shiftDen
    rw [hd]
    ring
  · unfold shiftYNum
    rw [hy, mul_assoc]

end Q473.Variety.Legendre473
