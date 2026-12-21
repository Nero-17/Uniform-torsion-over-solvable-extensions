import Legendre473ActualSumReciprocalDecode
import Legendre473ActualSumLocal

namespace Q473.Legendre473.SumOverlap
open scoped Classical
set_option backward.isDefEq.respectTransparency false

variable {K : Type} [Field K] [Algebra ℚ K] [CharZero K]

theorem actual_sum_reciprocal_local (f : sumPairOpen →ₐ[ℚ] K) (k e : K)
    (hk : cubicDifference (a f) (b f)*k = 1)
    (he : (1+(4-a f-b f)*(t f k)^2)*e = 1) :
    pointEquiv K ((fieldPointEquiv K).symm (fieldChart (reciprocal f k e hk he))) =
      pointEquiv K (some (finiteEquiv K (f.comp left))) +
      pointEquiv K (some (finiteEquiv K (f.comp right))) :=
  reciprocal_weierstrass_decode f k e hk he (actual_sum_local f)

theorem actual_sum_reciprocal_local_input (p q : FinitePoint K)
    (hs : p.val.2 + q.val.2 ≠ 0)
    (hD : cubicDifference p.val.1 q.val.1 ≠ 0)
    (hn : 1+(4-p.val.1-q.val.1)*
      ((p.val.2+q.val.2)*(cubicDifference p.val.1 q.val.1)⁻¹)^2 ≠ 0) :
    ∃ (f : sumPairOpen →ₐ[ℚ] K) (k e : K)
      (hk : cubicDifference (a f) (b f)*k = 1)
      (he : (1+(4-a f-b f)*(t f k)^2)*e = 1),
      f.comp left = (finiteEquiv K).symm p ∧
      f.comp right = (finiteEquiv K).symm q ∧
      pointEquiv K ((fieldPointEquiv K).symm (fieldChart (reciprocal f k e hk he))) =
        pointEquiv K (some p) + pointEquiv K (some q) := by
  obtain ⟨f, k, e, hk, he, hl, hr, _, _⟩ := actual_sum_input p q hs hD hn
  refine ⟨f, k, e, hk, he, hl, hr, ?_⟩
  rw [actual_sum_reciprocal_local, hl, hr, Equiv.apply_symm_apply, Equiv.apply_symm_apply]

end Q473.Legendre473.SumOverlap