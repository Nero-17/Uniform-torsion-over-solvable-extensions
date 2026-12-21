import Legendre473LocalDiagonalValue
import Legendre473ActualSumSecantLocal

namespace Q473.Legendre473.SumOverlap
open scoped Classical
set_option backward.isDefEq.respectTransparency false

variable {K : Type} [Field K] [Algebra ℚ K] [CharZero K]

theorem actual_sum_local (f : sumPairOpen →ₐ[ℚ] K) :
    pointEquiv K (some (finiteEquiv K (f.comp sumPairEval))) =
      pointEquiv K (some (finiteEquiv K (f.comp left))) +
      pointEquiv K (some (finiteEquiv K (f.comp right))) := by
  by_cases hx : a f = b f
  · exact (actual_sum_same_x f hx).2
  · exact actual_sum_secant_local f hx

theorem actual_sum_local_chart (f : sumPairOpen →ₐ[ℚ] K) :
    fieldChart (f.comp sumPairEval) =
      fieldPoint ((pointEquiv K).symm
        (pointEquiv K (some (finiteEquiv K (f.comp left))) +
         pointEquiv K (some (finiteEquiv K (f.comp right))))) := by
  rw [← actual_sum_local f, Equiv.symm_apply_apply]
  change fieldChart (f.comp sumPairEval) =
    fieldChart ((finiteEquiv K).symm (finiteEquiv K (f.comp sumPairEval)))
  rw [Equiv.symm_apply_apply]

end Q473.Legendre473.SumOverlap
