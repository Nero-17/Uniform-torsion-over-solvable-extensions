import Legendre473BaseEval
import Legendre473AddShift

noncomputable section
namespace Q473.Legendre473
open MvPolynomial Q473.Variety.Legendre473

variable {R : Type*} [CommRing R] [Algebra ℚ R]
variable (r s t : R) (h₁ : r + s + t = 4) (h₂ : r*s + r*t + s*t = 3)
  (h₃ : r*s*t = 0)

include h₁ h₂ h₃ in
private theorem shiftRecipCubic (a b : R) :
    b * (a - r*b) * (a - s*b) * (a - t*b) = b*a*(a-b)*(a-3*b) := by
  linear_combination -a^2*b^2*h₁ + a*b^3*h₂ - b^4*h₃

private theorem shiftRecipEquation (A B C d : R)
    (hc : C^2 = B*A*(A-B)*(A-3*B)) (hd : A*d = 1) :
    aeval ![B*d, C*d^2] (equation true) = 0 := by
  have he : (C*d^2)^2 = B*d*(1-B*d)*(1-3*(B*d)) := by
    calc
      _ = B*d*(A*d)*(A*d-B*d)*(A*d-3*(B*d)) := by
        rw [mul_pow, hc]
        ring
      _ = _ := by rw [hd, mul_one]
  simpa [equation] using sub_eq_zero.mpr he

variable (a b c d : R) (hc : c^2 = b*a*(a-b)*(a-3*b))
  (hd : shiftXNum r s t a b * d = 1)

include h₁ h₂ h₃ hc hd in
private theorem shiftRecipValid :
    aeval ![shiftDen r a b * d, shiftYNum r s t c * d^2] (equation true) = 0 := by
  refine shiftRecipEquation (shiftXNum r s t a b) (shiftDen r a b)
    (shiftYNum r s t c) d ?_ hd
  rw [← shiftRecipCubic r s t h₁ h₂ h₃]
  apply shift_curve
  rw [shiftRecipCubic r s t h₁ h₂ h₃, hc]

def shiftRecipEval : Chart true →ₐ[ℚ] R :=
  chartEval true _ _ (shiftRecipValid r s t h₁ h₂ h₃ a b c d hc hd)

@[simp] theorem shiftRecipEval_x :
    shiftRecipEval r s t h₁ h₂ h₃ a b c d hc hd (x true) = shiftDen r a b * d := by
  unfold shiftRecipEval
  exact chartEval_x _ _ _ _

@[simp] theorem shiftRecipEval_y :
    shiftRecipEval r s t h₁ h₂ h₃ a b c d hc hd (y true) = shiftYNum r s t c * d^2 := by
  unfold shiftRecipEval
  exact chartEval_y _ _ _ _

end Q473.Legendre473
