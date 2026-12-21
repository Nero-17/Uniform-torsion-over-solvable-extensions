import Legendre473InverseFiniteCases
import Legendre473ActualPairVariety

namespace Q473.Legendre473
open Q473Plus.Lie
open scoped Classical
set_option backward.isDefEq.respectTransparency false
variable {K : Type} [Field K] [Algebra ℚ K] [CharZero K]

theorem inverseFinitePointZero (P Q : FinitePoint K)
    (hx : Q.val.1 = P.val.1) (hy : Q.val.2 = -P.val.2) :
    (pointEquiv K).symm
      (pointEquiv K (some P) + pointEquiv K (some Q)) = none := by
  have hQ : Q = FinitePoint.flip P := Subtype.ext (Prod.ext hx hy)
  rw [hQ]
  apply (pointEquiv K).injective
  rw [Equiv.apply_symm_apply, actual_point_flip, add_neg_cancel] <;> rfl

theorem inverseFiniteLeftPoint (p q : Chart false →ₐ[ℚ] K) (j e : K)
    (hj : (q (y false)-p (y false))*j = 1)
    (he : inversePairA (p (x false)) (q (x false))
      ((q (x false)-p (x false))*j)*e = 1)
    (hx : q (x false) = p (x false)) :
    fieldChart (inversePairEval p q j e hj he) =
      fieldPoint ((pointEquiv K).symm
        (pointEquiv K (some (finiteEquiv K p)) +
         pointEquiv K (some (finiteEquiv K q)))) := by
  rcases inverseFiniteCases p q j e hj he with h | h
  · obtain ⟨ha,hd,_,_,hf⟩ := h
    rw [inverseFinitePointZero (finiteEquiv K p) (finiteEquiv K q) ha hd]
    exact hf
  · exact (h.1 (sub_eq_zero.mpr hx)).elim

end Q473.Legendre473
