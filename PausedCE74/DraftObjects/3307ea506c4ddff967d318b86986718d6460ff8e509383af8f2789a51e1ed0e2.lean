import Legendre473ActualSumComplete
import Legendre473ActualSumReciprocalInput

namespace Q473.Legendre473.SumOverlap
open scoped Classical
set_option backward.isDefEq.respectTransparency false

variable {K : Type} [Field K] [Algebra ℚ K]

theorem sum_open_y_ne_zero (f : sumPairOpen →ₐ[ℚ] K) :
    (f.comp left) (y false) + (f.comp right) (y false) ≠ 0 := by
  let j := IsLocalization.Away.invSelf (S := sumPairOpen) sumPairDen
  have hj : sumDiagIn (sumPairLeft (y false) + sumPairRight (y false)) * j = 1 :=
    IsLocalization.Away.mul_invSelf (S := sumPairOpen) sumPairDen
  have hi := congrArg f hj
  rw [map_mul f, map_one f, map_add sumDiagIn, map_add f] at hi
  intro h
  change f (sumDiagIn (sumPairLeft (y false))) +
    f (sumDiagIn (sumPairRight (y false))) = 0 at h
  rw [h, zero_mul] at hi
  exact zero_ne_one hi

theorem sum_open_input_iff (p q : Chart false →ₐ[ℚ] K) :
    (∃ f : sumPairOpen →ₐ[ℚ] K, f.comp left = p ∧ f.comp right = q) ↔
      p (y false) + q (y false) ≠ 0 := by
  constructor
  · rintro ⟨f, rfl, rfl⟩
    exact sum_open_y_ne_zero f
  · exact sum_input_lift p q

theorem sum_open_no_flip (f : sumPairOpen →ₐ[ℚ] K) :
    finiteEquiv K (f.comp right) ≠ FinitePoint.flip (finiteEquiv K (f.comp left)) := by
  intro h
  have hy := congrArg (fun p : FinitePoint K => p.val.2) h
  change (f.comp right) (y false) = -((f.comp left) (y false)) at hy
  apply sum_open_y_ne_zero f
  rw [hy, add_neg_cancel]

theorem sum_open_no_flip_lift (p : FinitePoint K) :
    ¬ ∃ f : sumPairOpen →ₐ[ℚ] K,
      f.comp left = (finiteEquiv K).symm p ∧
      f.comp right = (finiteEquiv K).symm (FinitePoint.flip p) := by
  rintro ⟨f, hl, hr⟩
  apply sum_open_no_flip f
  rw [hl, hr, Equiv.apply_symm_apply, Equiv.apply_symm_apply]

end Q473.Legendre473.SumOverlap