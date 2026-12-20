import Legendre473AddEval
import Legendre473AddPoints
import Legendre473BasePoint

noncomputable section
namespace Q473.Legendre473

open Q473Plus.Lie WeierstrassCurve
open scoped Classical

variable {K : Type*} [Field K] [Algebra ℚ K] [CharZero K]

theorem finiteEval_nonsingular (p : Chart false →ₐ[ℚ] K) :
    (terminal19Curve.baseChange K).toAffine.Nonsingular (p (x false)) (p (y false)) := by
  apply (finitePoint_iff _ _).mpr
  rw [finite_relation p]
  ring

def finiteEvalPoint (p : Chart false →ₐ[ℚ] K) :
    (terminal19Curve.baseChange K).toAffine.Point :=
  Affine.Point.some _ _ (finiteEval_nonsingular p)

theorem secantEval_point (p q : Chart false →ₐ[ℚ] K) (d : K)
    (hd : (q (x false) - p (x false)) * d = 1) :
    finiteEvalPoint (secantEval p q d hd) = finiteEvalPoint p + finiteEvalPoint q := by
  have hx : p (x false) ≠ q (x false) := by
    intro he
    rw [he, sub_self, zero_mul] at hd
    exact zero_ne_one hd
  have hs : (q (y false) - p (y false)) * d =
      (p (y false) - q (y false)) / (p (x false) - q (x false)) := by
    apply (eq_div_iff (sub_ne_zero.mpr hx)).mpr
    linear_combination -(q (y false) - p (y false)) * hd
  obtain ⟨hu, hv⟩ := secantEval_coordinates p q d hd
  obtain ⟨_, he⟩ := secant_add_some (finiteEval_nonsingular p) (finiteEval_nonsingular q)
    hx hs hu (v := secantEval p q d hd (y false)) (by rw [hu]; exact hv)
  exact he.symm

end Q473.Legendre473
