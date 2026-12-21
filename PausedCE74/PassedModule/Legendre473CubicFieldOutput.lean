import Legendre473CubicInverseZero
import Legendre473DoubleOriginCubic

namespace Q473.Legendre473
open scoped Classical
set_option backward.isDefEq.respectTransparency false
variable {K : Type} [Field K] [Algebra ℚ K] [CharZero K]

theorem cubic_field_output (p q : FinitePoint K)
    (hd : cubicDifference p.val.1 q.val.1 ≠ 0)
    (hn : 1+(4-p.val.1-q.val.1)*
      ((p.val.2+q.val.2)*(cubicDifference p.val.1 q.val.1)⁻¹)^2 ≠ 0) :
    ∃ r : Chart true →ₐ[ℚ] K,
      pointEquiv K ((fieldPointEquiv K).symm (fieldChart r)) =
        pointEquiv K (some p) + pointEquiv K (some q) := by
  by_cases hs : p.val.2 + q.val.2 = 0
  · have hx := cubic_sum_zero_same_x p.val.1 q.val.1 p.val.2 q.val.2
      (cubicDifference p.val.1 q.val.1)⁻¹ (by rw [p.property]; ring)
      (by rw [q.property]; ring) (mul_inv_cancel₀ hd) hs
    have hq : q = FinitePoint.flip p := by
      apply Subtype.ext
      exact Prod.ext hx.symm (by change q.val.2 = -p.val.2; linear_combination hs)
    refine ⟨infinityEval K, ?_⟩
    rw [hq, actual_point_flip, add_neg_cancel]
    change pointEquiv K ((fieldPointEquiv K).symm (fieldPointEquiv K none)) = 0
    rw [Equiv.symm_apply_apply] <;> rfl
  · obtain ⟨f,k,e,hk,he,_,_,hv⟩ :=
      SumOverlap.actual_sum_reciprocal_local_input p q hs hd hn
    exact ⟨SumOverlap.reciprocal f k e hk he, hv⟩

end Q473.Legendre473
