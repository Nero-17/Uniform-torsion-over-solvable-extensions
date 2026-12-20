import Legendre473PairFieldCases
import Legendre473AddPoints

noncomputable section
namespace Q473.Legendre473
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Q473Plus.Lie
open scoped Classical
set_option backward.isDefEq.respectTransparency false

theorem secant_pair_field_case {L : Type} [Field L] [Algebra ℚ L] [CharZero L]
    (plus : fieldTarget ⨯ fieldTarget ⟶ fieldTarget)
    (p q r : FinitePoint L) (d : L) (hx : p.val.1 ≠ q.val.1)
    (hd : (q.val.1 - p.val.1) * d = 1)
    (hu : r.val.1 = ((q.val.2 - p.val.2) * d)^2 + 4 - p.val.1 - q.val.1)
    (hv : r.val.2 = (q.val.2 - p.val.2) * d * (p.val.1 - r.val.1) - p.val.2)
    (he : prod.lift (fieldPoint (some p)) (fieldPoint (some q)) ≫ plus =
      fieldPoint (some r)) :
    prod.lift (fieldPoint (some p)) (fieldPoint (some q)) ≫ plus =
      fieldPoint ((pointEquiv L).symm (pointEquiv L (some p) + pointEquiv L (some q))) := by
  have hs : (q.val.2 - p.val.2) * d = (p.val.2 - q.val.2) / (p.val.1 - q.val.1) := by
    apply (eq_div_iff (sub_ne_zero.mpr hx)).2
    linear_combination (p.val.2 - q.val.2) * hd
  obtain ⟨_, h⟩ := secant_add_some (K := L)
    ((finitePoint_iff _ _).mpr p.property) ((finitePoint_iff _ _).mpr q.property)
    hx hs hu hv
  have add : pointEquiv L (some p) + pointEquiv L (some q) = pointEquiv L (some r) := h
  rw [add, Equiv.symm_apply_apply]
  exact he

end Q473.Legendre473
