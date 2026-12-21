import Legendre473DecodedPair
import Legendre473ActualSumLocal

namespace Q473.Legendre473.SumOverlap
open scoped Classical
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Q473Plus.Lie
set_option backward.isDefEq.respectTransparency false
local instance : terminal19Curve.IsElliptic := ⟨terminal19_curve_smooth⟩
variable {K : Type} [Field K] [Algebra ℚ K] [CharZero K]

private theorem decoded_finite_chart473 (g : Chart false →ₐ[ℚ] K) :
    decodedValue473 (fieldChart g) = pointEquiv K (some (finiteEquiv K g)) := by
  unfold decodedValue473
  apply congrArg (pointEquiv K)
  apply (fieldPointEquiv K).injective
  rw [Equiv.apply_symm_apply]
  change fieldChart g = fieldChart ((finiteEquiv K).symm (finiteEquiv K g))
  rw [Equiv.symm_apply_apply]

theorem decoded_sum_local_value (g : sumPairOpen →ₐ[ℚ] K) :
    decodedValue473 (fieldChart (g.comp sumPairEval)) =
      decodedValue473 (fieldChart (g.comp left)) +
      decodedValue473 (fieldChart (g.comp right)) := by
  rw [decoded_finite_chart473, decoded_finite_chart473, decoded_finite_chart473]
  exact actual_sum_local g

theorem decoded_sum_local_eval {T : Over (Spec (.of ℚ))}
    (a : fieldSource K ⟶ T) (f : T ⟶ fieldTarget)
    (x : fieldSource K ⟶ fieldTarget ⨯ fieldTarget)
    (g : sumPairOpen →ₐ[ℚ] K)
    (hl : x ≫ prod.fst = fieldChart (g.comp left))
    (hr : x ≫ prod.snd = fieldChart (g.comp right))
    (ho : a ≫ f = fieldChart (g.comp sumPairEval)) :
    decodedValue473 (a ≫ f) =
      decodedValue473 (x ≫ prod.fst) + decodedValue473 (x ≫ prod.snd) := by
  rw [hl, hr, ho]
  exact decoded_sum_local_value g
end Q473.Legendre473.SumOverlap