import Legendre473InverseSecantRead
import Legendre473AddPoints

namespace Q473.Legendre473
open Q473Plus.Lie WeierstrassCurve
local instance : terminal19Curve.IsElliptic := ⟨terminal19_curve_smooth⟩
open scoped Classical
set_option backward.isDefEq.respectTransparency false
variable {K : Type} [Field K] [Algebra ℚ K] [CharZero K]

theorem inverseSecantPoint (p q : Chart false →ₐ[ℚ] K) (j e : K)
    (hj : (q (y false)-p (y false))*j = 1)
    (he : inversePairA (p (x false)) (q (x false))
      ((q (x false)-p (x false))*j)*e = 1)
    (hab : q (x false)-p (x false) ≠ 0) :
    let f := inversePairEval p q j e hj he
    ∃ r : FinitePoint K, r.val = (1 / f (x true), f (y true) / f (x true)^2) ∧
      (pointEquiv K).symm (pointEquiv K (some (finiteEquiv K p)) +
        pointEquiv K (some (finiteEquiv K q))) = some r := by
  intro f
  obtain ⟨_,hu,hv,hcurve⟩ := inverseSecantRead p q j e hj he hab
  let m := (q (y false)-p (y false))/(q (x false)-p (x false))
  let u := m^2+4-p (x false)-q (x false)
  let v := m*(p (x false)-u)-p (y false)
  have hx : p (x false) ≠ q (x false) := (sub_ne_zero.mp hab).symm
  have hs : m = (p (y false)-q (y false))/(p (x false)-q (x false)) := by
    unfold m
    rw [← neg_sub (p (y false)) (q (y false)),
      ← neg_sub (p (x false)) (q (x false)), neg_div_neg_eq]
  have hp := (finitePoint_iff _ _).mpr (finiteEquiv K p).property
  have hq := (finitePoint_iff _ _).mpr (finiteEquiv K q).property
  obtain ⟨_,hadd⟩ := secant_add_some (s := m) (u := u) (v := v) hp hq hx hs rfl rfl
  refine ⟨⟨(u,v),hcurve⟩,Prod.ext hu.symm hv.symm,?_⟩
  apply (pointEquiv K).injective
  rw [Equiv.apply_symm_apply]
  exact hadd

end Q473.Legendre473
