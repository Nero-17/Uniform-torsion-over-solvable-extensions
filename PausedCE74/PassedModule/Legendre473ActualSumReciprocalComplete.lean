import Legendre473ActualSumReciprocalDecode
import Legendre473ActualSumComplete

namespace Q473.Legendre473.SumOverlap
open CategoryTheory CategoryTheory.Limits
open scoped Classical
set_option backward.isDefEq.respectTransparency false

theorem actual_sum_reciprocal_complete {K : Type} [Field K] [Algebra ℚ K] [CharZero K]
    (f : sumPairOpen →ₐ[ℚ] K) (k e : K)
    (hk : cubicDifference (a f) (b f)*k = 1)
    (he : (1+(4-a f-b f)*(t f k)^2)*e = 1)
    (plus : fieldTarget ⨯ fieldTarget ⟶ fieldTarget)
    (agree : prod.lift (fieldChart (f.comp left)) (fieldChart (f.comp right)) ≫ plus =
      fieldChart (reciprocal f k e hk he)) :
    pointEquiv K ((fieldPointEquiv K).symm (fieldChart (reciprocal f k e hk he))) =
      pointEquiv K (some (finiteEquiv K (f.comp left))) +
      pointEquiv K (some (finiteEquiv K (f.comp right))) := by
  have h := actual_sum_complete f plus (agree.trans (actual_sum_field f k e hk he).symm)
  dsimp only at h
  have ha : prod.lift (fieldPoint (some (finiteEquiv K (f.comp left))))
      (fieldPoint (some (finiteEquiv K (f.comp right)))) ≫ plus =
      fieldChart (reciprocal f k e hk he) := by
    change prod.lift (fieldChart ((finiteEquiv K).symm (finiteEquiv K (f.comp left))))
      (fieldChart ((finiteEquiv K).symm (finiteEquiv K (f.comp right)))) ≫ plus = _
    simpa only [Equiv.symm_apply_apply] using agree
  rw [ha] at h
  rw [h]
  change pointEquiv K ((fieldPointEquiv K).symm ((fieldPointEquiv K)
    ((pointEquiv K).symm (pointEquiv K (some (finiteEquiv K (f.comp left))) +
      pointEquiv K (some (finiteEquiv K (f.comp right))))))) = _
  rw [Equiv.symm_apply_apply, Equiv.apply_symm_apply]

end Q473.Legendre473.SumOverlap