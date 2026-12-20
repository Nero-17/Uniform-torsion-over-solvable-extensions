import Legendre473BaseEval
import Legendre473AddSecant

noncomputable section
namespace Q473.Legendre473
open MvPolynomial
variable {R : Type*} [CommRing R] [Algebra ℚ R]

def finiteEval (a c : R) (h : c ^ 2 = a * (a - 1) * (a - 3)) :
    Chart false →ₐ[ℚ] R :=
  chartEval false a c (by simp [equation, map_ofNat, h])

@[simp] theorem finiteEval_x (a c : R) (h : c ^ 2 = a * (a - 1) * (a - 3)) :
    finiteEval a c h (x false) = a := chartEval_x _ _ _ _

@[simp] theorem finiteEval_y (a c : R) (h : c ^ 2 = a * (a - 1) * (a - 3)) :
    finiteEval a c h (y false) = c := chartEval_y _ _ _ _

theorem finite_relation (p : Chart false →ₐ[ℚ] R) :
    p (y false) ^ 2 = p (x false) * (p (x false) - 1) * (p (x false) - 3) := by
  have h := congrArg p (chart_equation false)
  simpa [equation, map_ofNat, sub_eq_zero, x, y] using h

def secantEval (p q : Chart false →ₐ[ℚ] R) (d : R)
    (hd : (q (x false) - p (x false)) * d = 1) : Chart false →ₐ[ℚ] R :=
  let m := (q (y false) - p (y false)) * d
  let a := m ^ 2 + 4 - p (x false) - q (x false)
  finiteEval a (m * (p (x false) - a) - p (y false))
    (Q473.Variety.Legendre473.secant_on_curve (finite_relation p) (finite_relation q)
      (m := m) (by dsimp [m]; rw [mul_assoc, mul_comm d, hd, mul_one])
      ⟨⟨_, d, hd, (mul_comm _ _).trans hd⟩, rfl⟩)

theorem secantEval_coordinates (p q : Chart false →ₐ[ℚ] R) (d : R)
    (hd : (q (x false) - p (x false)) * d = 1) :
    let m := (q (y false) - p (y false)) * d
    let a := m ^ 2 + 4 - p (x false) - q (x false)
    secantEval p q d hd (x false) = a ∧
      secantEval p q d hd (y false) = m * (p (x false) - a) - p (y false) := by
  simp only [secantEval, finiteEval_x, finiteEval_y, and_self]

end Q473.Legendre473
