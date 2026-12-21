import Legendre473ActualSumReciprocalLocal

namespace Q473.Legendre473
open Q473Plus.Lie WeierstrassCurve
open scoped Classical
set_option backward.isDefEq.respectTransparency false

variable {K : Type} [Field K] [Algebra ℚ K] [CharZero K]

private theorem inverse_finite_points {a b c d : K}
    (hp : (terminal19Curve.baseChange K).toAffine.Nonsingular a c)
    (hq : (terminal19Curve.baseChange K).toAffine.Nonsingular b d)
    (hx : a = b) (hy : c+d = 0) :
    Affine.Point.some a c hp + Affine.Point.some b d hq = 0 := by
  subst b
  have hd : d = -c := by linear_combination hy
  subst d
  have hn : -(Affine.Point.some a c hp) = Affine.Point.some a (-c) hq := by
    rw [Affine.Point.neg_some]
    simp [Affine.negY, terminal19Curve, WeierstrassCurve.baseChange, WeierstrassCurve.map]
  rw [← hn, add_neg_cancel]

theorem cubic_inverse_zero (p q : Chart false →ₐ[ℚ] K)
    (hx : p (x false) = q (x false))
    (hy : p (y false) + q (y false) = 0)
    (k e : K) (r : Chart true →ₐ[ℚ] K)
    (hu : r (x true) = ((p (y false) + q (y false))*k)^2*e) :
    fieldChart r = fieldPoint (K := K) none ∧
    finiteEvalPoint p + finiteEvalPoint q = 0 ∧
    pointEquiv K ((fieldPointEquiv K).symm (fieldChart r)) =
      pointEquiv K (some (finiteEquiv K p)) + pointEquiv K (some (finiteEquiv K q)) := by
  have hz : r (x true) = 0 := by simp [hu, hy]
  have hr : fieldChart r = fieldPoint (K := K) none := by
    rw [infinityEval_unique r hz]
    rfl
  have ha : finiteEvalPoint p + finiteEvalPoint q = 0 :=
    inverse_finite_points (finiteEval_nonsingular p) (finiteEval_nonsingular q) hx hy
  refine ⟨hr, ha, ?_⟩
  rw [hr]
  change pointEquiv K ((fieldPointEquiv K).symm (fieldPointEquiv K none)) =
    finiteEvalPoint p + finiteEvalPoint q
  rw [Equiv.symm_apply_apply, ha]
  rfl

end Q473.Legendre473
