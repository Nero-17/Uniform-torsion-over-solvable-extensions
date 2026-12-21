import Legendre473InverseLeftPoint
import Legendre473InverseSecantPoint
import Legendre473ActualSecantReciprocal

namespace Q473.Legendre473
open scoped Classical
open CategoryTheory AlgebraicGeometry
set_option backward.isDefEq.respectTransparency false
variable {K : Type} [Field K] [Algebra ℚ K] [CharZero K]
    (p q : Chart false →ₐ[ℚ] K) (j e : K)
    (hj : (q (y false)-p (y false))*j = 1)
    (he : inversePairA (p (x false)) (q (x false))
      ((q (x false)-p (x false))*j)*e = 1)

theorem inverseUnifiedPoint :
    fieldChart (inversePairEval p q j e hj he) =
      fieldPoint ((pointEquiv K).symm
        (pointEquiv K (some (finiteEquiv K p)) +
         pointEquiv K (some (finiteEquiv K q)))) := by
  by_cases hx : q (x false) = p (x false)
  · exact inverseFiniteLeftPoint p q j e hj he hx
  have hab := sub_ne_zero.mpr hx
  have hd := mul_inv_cancel₀ hab
  obtain ⟨r,hr,hadd⟩ := inverseSecantPoint p q j e hj he hab
  obtain ⟨_,hu,hv,_⟩ := inverseSecantRead p q j e hj he hab
  obtain ⟨hsx,hsy⟩ := secantEval_coordinates p q _ hd
  have hval : r = finiteEquiv K (secantEval p q _ hd) := by
    apply Subtype.ext
    rw [hr]
    apply Prod.ext
    · exact hu.trans (by simpa only [div_eq_mul_inv] using hsx.symm)
    · exact hv.trans (by simpa only [div_eq_mul_inv] using hsy.symm)
  rw [hadd,hval,fieldPoint,Equiv.symm_apply_apply]
  exact (actual_secant_reciprocal_field p q _ j e hd hj he).symm

theorem inverseUnifiedMorphism :
    inversePairMorphism p q j e hj he =
      (fieldPoint ((pointEquiv K).symm
        (pointEquiv K (some (finiteEquiv K p)) +
         pointEquiv K (some (finiteEquiv K q))))).left := by
  exact congrArg (fun z : fieldSource K ⟶ fieldTarget => z.left)
    (inverseUnifiedPoint p q j e hj he)

end Q473.Legendre473
