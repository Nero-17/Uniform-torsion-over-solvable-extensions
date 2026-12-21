import Legendre473RefinedCubicEval
import Legendre473ReciprocalIdentity

noncomputable section
namespace Q473.Legendre473.RefinedCubicEval
open CategoryTheory AlgebraicGeometry Q473Plus.Lie
open scoped Classical
local instance : terminal19Curve.IsElliptic := ⟨terminal19_curve_smooth⟩
set_option backward.isDefEq.respectTransparency false

def parameter := (left (y false)+right (y false))*denInv

theorem cubicValid :
    (inversePairC (left (x false)) (right (x false)) (left (y false)) parameter*normInv^2)^2 =
    (parameter^2*normInv)*(1-parameter^2*normInv)*(1-3*(parameter^2*normInv)) := by
  let a := left (x false)
  let b := right (x false)
  let c := left (y false)
  let d := right (y false)
  have hc : c^2 = a*(a-1)*(a-3) := finite_relation left
  have hd : d^2 = b*(b-1)*(b-3) := finite_relation right
  have hk : cubicDifference a b*denInv = 1 := denEq
  have hs : parameter*(d-c) = b-a := by
    have h : (c+d)*(d-c) = (b-a)*cubicDifference a b := by
      unfold cubicDifference
      linear_combination hd - hc
    change (c+d)*denInv*(d-c) = b-a
    rw [mul_right_comm,h,mul_assoc,hk,mul_one]
  have ht : parameter*cubicDifference a b = c+d := by
    change (c+d)*denInv*cubicDifference a b = c+d
    rw [mul_assoc,mul_comm denInv,hk,mul_one]
  have he := reciprocal_chart_equation a b c d parameter normInv hc hs ht normEq
  have hC : inversePairC a b c parameter =
      parameter*(a*parameter^2-(1+(4-a-b)*parameter^2)-c*parameter^3) := by
    unfold inversePairC inversePairA
    ring
  change (inversePairC a b c parameter*normInv^2)^2 = _
  rw [hC]
  exact he

def output : Chart true →ₐ[ℚ] Source :=
  chartEval true (parameter^2*normInv)
    (inversePairC (left (x false)) (right (x false)) (left (y false)) parameter*normInv^2)
    (by simpa [equation] using sub_eq_zero.mpr cubicValid)

theorem actualCubicSpec {K : Type} [Field K] [Algebra ℚ K] [CharZero K]
    (g : Source →ₐ[ℚ] K) :
    Spec.map (CommRingCat.ofHom g.toRingHom) ≫
      (Spec.map (CommRingCat.ofHom output.toRingHom) ≫ legendreInr) =
      (fieldPoint ((pointEquiv K).symm
        (pointEquiv K (some (finiteEquiv K (g.comp left))) +
         pointEquiv K (some (finiteEquiv K (g.comp right)))))).left := by
  apply refinedCubicEval g output
  · exact chartEval_x _ _ _ _
  · exact chartEval_y _ _ _ _

end Q473.Legendre473.RefinedCubicEval
