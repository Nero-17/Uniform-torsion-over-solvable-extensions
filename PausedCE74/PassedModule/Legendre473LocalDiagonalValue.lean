import Legendre473ActualDiagonalX
import Legendre473ActualSumReciprocal

namespace Q473.Legendre473.SumOverlap
open scoped Classical
set_option backward.isDefEq.respectTransparency false

theorem local_diagonal_value {K : Type} [Field K] [Algebra ℚ K] [CharZero K]
    (f : sumPairOpen →ₐ[ℚ] K) (hx : a f = b f) :
    let p := finiteEquiv K (f.comp left)
    fieldChart (f.comp sumPairEval) =
      fieldPoint ((pointEquiv K).symm
        (pointEquiv K (some p) + pointEquiv K (some p))) := by
  intro p
  obtain ⟨hp, hd⟩ := actual_sum_same_x f hx
  rw [← hp] at hd
  have he : pointEquiv K (some (finiteEquiv K (f.comp sumPairEval))) =
      pointEquiv K (some p) + pointEquiv K (some p) := hd
  rw [← he, Equiv.symm_apply_apply]
  change fieldChart (f.comp sumPairEval) =
    fieldChart ((finiteEquiv K).symm (finiteEquiv K (f.comp sumPairEval)))
  rw [Equiv.symm_apply_apply]

end Q473.Legendre473.SumOverlap
