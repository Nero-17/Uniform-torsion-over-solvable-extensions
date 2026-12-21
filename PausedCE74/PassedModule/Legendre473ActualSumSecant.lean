import Legendre473ActualSumReciprocal
import Legendre473SecantPairCases

namespace Q473.Legendre473.SumOverlap
open scoped Classical
open CategoryTheory CategoryTheory.Limits
set_option backward.isDefEq.respectTransparency false
variable {K : Type} [Field K] [Algebra ℚ K] [CharZero K]

theorem actual_sum_secant (f : sumPairOpen →ₐ[ℚ] K)
    (plus : fieldTarget ⨯ fieldTarget ⟶ fieldTarget)
    (hx : a f ≠ b f)
    (agree : prod.lift (fieldChart (f.comp left)) (fieldChart (f.comp right)) ≫ plus =
      fieldChart (f.comp sumPairEval)) :
    let p := finiteEquiv K (f.comp left)
    let q := finiteEquiv K (f.comp right)
    prod.lift (fieldPoint (some p)) (fieldPoint (some q)) ≫ plus =
      fieldPoint ((pointEquiv K).symm (pointEquiv K (some p) + pointEquiv K (some q))) := by
  intro p q
  have hc : c f ^ 2 = a f*(a f-1)*(a f-3) := finite_relation (f.comp left)
  have hd : d f ^ 2 = b f*(b f-1)*(b f-3) := finite_relation (f.comp right)
  have hj : (c f + d f) * f denominatorInv = 1 := by
    simpa only [c, d, map_add, map_mul, map_one] using congrArg f den_eq
  have hi := mul_inv_cancel₀ (sub_ne_zero.mpr hx.symm)
  have hm : cubicDifference (a f) (b f)*f denominatorInv =
      (d f-c f)*(b f-a f)⁻¹ := by
    have he : (b f-a f)*cubicDifference (a f) (b f) = (d f-c f)*(c f+d f) := by
      unfold cubicDifference
      linear_combination hc - hd
    calc
      _ = (b f-a f)*cubicDifference (a f) (b f)*f denominatorInv*(b f-a f)⁻¹ := by
        linear_combination -(cubicDifference (a f) (b f)*f denominatorInv)*hi
      _ = _ := by rw [he, mul_assoc (d f-c f) (c f+d f), hj, mul_one]
  let r := finiteEquiv K (f.comp sumPairEval)
  apply secant_pair_field_case plus p q r (b f-a f)⁻¹ hx hi
  · have h := sum_x f
    rw [hm] at h
    exact h
  · have h := sum_y f
    rw [hm] at h
    exact h
  · change prod.lift (fieldChart ((finiteEquiv K).symm (finiteEquiv K (f.comp left))))
      (fieldChart ((finiteEquiv K).symm (finiteEquiv K (f.comp right)))) ≫ plus =
      fieldChart ((finiteEquiv K).symm (finiteEquiv K (f.comp sumPairEval)))
    simpa only [Equiv.symm_apply_apply] using agree

end Q473.Legendre473.SumOverlap
