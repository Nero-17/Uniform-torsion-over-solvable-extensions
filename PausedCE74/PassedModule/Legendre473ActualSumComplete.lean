import Legendre473ActualDiagonalX
import Legendre473ActualSumSecant

namespace Q473.Legendre473.SumOverlap
open CategoryTheory CategoryTheory.Limits
open scoped Classical
set_option backward.isDefEq.respectTransparency false

variable {K : Type} [Field K] [Algebra ℚ K] [CharZero K]

theorem actual_sum_complete (f : sumPairOpen →ₐ[ℚ] K)
    (plus : fieldTarget ⨯ fieldTarget ⟶ fieldTarget)
    (agree : prod.lift (fieldChart (f.comp left)) (fieldChart (f.comp right)) ≫ plus =
      fieldChart (f.comp sumPairEval)) :
    let p := finiteEquiv K (f.comp left)
    let q := finiteEquiv K (f.comp right)
    prod.lift (fieldPoint (some p)) (fieldPoint (some q)) ≫ plus =
      fieldPoint ((pointEquiv K).symm (pointEquiv K (some p) + pointEquiv K (some q))) := by
  by_cases hx : a f = b f
  · intro p q
    have hd := (actual_sum_same_x f hx).2
    have he : pointEquiv K (some (finiteEquiv K (f.comp sumPairEval))) =
        pointEquiv K (some p) + pointEquiv K (some q) := hd
    rw [← he, Equiv.symm_apply_apply]
    change prod.lift (fieldChart ((finiteEquiv K).symm (finiteEquiv K (f.comp left))))
      (fieldChart ((finiteEquiv K).symm (finiteEquiv K (f.comp right)))) ≫ plus =
      fieldChart ((finiteEquiv K).symm (finiteEquiv K (f.comp sumPairEval)))
    simpa only [Equiv.symm_apply_apply] using agree
  · exact actual_sum_secant f plus hx agree

end Q473.Legendre473.SumOverlap
