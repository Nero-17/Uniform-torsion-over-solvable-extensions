import Legendre473AddEval
import Legendre473AddShift

noncomputable section
namespace Q473.Legendre473
open Q473.Variety.Legendre473

variable {R : Type*} [CommRing R] [Algebra ℚ R]
variable (r s t a b c d : R)
    (hsum : r + s + t = 4) (hpair : r * s + r * t + s * t = 3)
    (hprod : r * s * t = 0)
    (h : c ^ 2 = b * a * (a - b) * (a - 3 * b))
    (hd : (a - r * b) * d = 1)

include hsum hpair hprod h hd in
theorem shiftEval_relation :
    let u := shiftXNum r s t a b * d
    (shiftYNum r s t c * d ^ 2) ^ 2 = u * (u - 1) * (u - 3) := by
  have factor (p q : R) :
      p * (p - q) * (p - 3 * q) = (p - r * q) * (p - s * q) * (p - t * q) := by
    linear_combination p ^ 2 * q * hsum - p * q ^ 2 * hpair + q ^ 3 * hprod
  have hc := shift_curve r s t a b c (by
    rw [h, mul_assoc b a, mul_assoc b, factor a b, mul_assoc b, mul_assoc b])
  have hinv : shiftDen r a b * d = 1 := hd
  have diff (k : R) :
      (shiftXNum r s t a b - k * shiftDen r a b) * d =
        shiftXNum r s t a b * d - k := by
    rw [sub_mul, mul_assoc k, hinv, mul_one]
  intro u
  have hf : u * (u - 1) * (u - 3) = (u - r) * (u - s) * (u - t) := by
    simpa only [mul_one] using factor u 1
  rw [hf, mul_pow, hc]
  unfold u
  rw [← diff r, ← diff s, ← diff t]
  conv_rhs => rw [← one_mul (((_ - _) * d) * ((_ - _) * d) * ((_ - _) * d)), ← hinv]
  ring

def shiftEval (r s t a b c d : R)
    (hsum : r + s + t = 4) (hpair : r * s + r * t + s * t = 3)
    (hprod : r * s * t = 0)
    (h : c ^ 2 = b * a * (a - b) * (a - 3 * b))
    (hd : (a - r * b) * d = 1) : Chart false →ₐ[ℚ] R :=
  finiteEval (shiftXNum r s t a b * d) (shiftYNum r s t c * d ^ 2)
    (shiftEval_relation r s t a b c d hsum hpair hprod h hd)

theorem shiftEval_coordinates :
    shiftEval r s t a b c d hsum hpair hprod h hd (x false) = shiftXNum r s t a b * d ∧
    shiftEval r s t a b c d hsum hpair hprod h hd (y false) = shiftYNum r s t c * d ^ 2 := by
  simp only [shiftEval, finiteEval_x, finiteEval_y, and_self]

end Q473.Legendre473
