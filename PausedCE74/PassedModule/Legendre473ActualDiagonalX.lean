import Legendre473ActualDiagonalLift

noncomputable section
namespace Q473.Legendre473
open scoped Classical

variable {K : Type} [Field K] [Algebra ℚ K] [CharZero K]

private theorem finite_chart_same_x (p q : Chart false →ₐ[ℚ] K)
    (hx : p (x false) = q (x false))
    (hs : p (y false) + q (y false) ≠ 0) : p = q := by
  have hp := finite_relation p
  rw [hx] at hp
  have hy : p (y false) = q (y false) := by
    apply sub_eq_zero.mp
    apply mul_left_cancel₀ hs
    rw [mul_zero]
    linear_combination hp - finite_relation q
  have he : MvPolynomial.aeval ![q (x false), q (y false)] (equation false) = 0 := by
    simp [equation, map_ofNat, finite_relation q]
  exact (chartEval_unique false _ _ he p hx hy).trans
    (chartEval_unique false _ _ he q rfl rfl).symm

theorem actual_sum_same_x (f : sumPairOpen →ₐ[ℚ] K)
    (hx : f (sumDiagIn (sumPairLeft (x false))) =
      f (sumDiagIn (sumPairRight (x false)))) :
    (f.comp (sumDiagIn.comp sumPairLeft) = f.comp (sumDiagIn.comp sumPairRight)) ∧
    finiteEvalPoint (f.comp sumPairEval) =
      finiteEvalPoint (f.comp (sumDiagIn.comp sumPairLeft)) +
      finiteEvalPoint (f.comp (sumDiagIn.comp sumPairRight)) := by
  let j := IsLocalization.Away.invSelf (S := sumPairOpen) sumPairDen
  have hj : sumDiagIn (sumPairLeft (y false) + sumPairRight (y false)) * j = 1 :=
    IsLocalization.Away.mul_invSelf (S := sumPairOpen) sumPairDen
  have hi := congrArg f hj
  rw [map_mul, map_add, map_add, map_one] at hi
  have hs : f (sumDiagIn (sumPairLeft (y false))) +
      f (sumDiagIn (sumPairRight (y false))) ≠ 0 := by
    intro h
    rw [h, zero_mul] at hi
    exact zero_ne_one hi
  have he := finite_chart_same_x (f.comp (sumDiagIn.comp sumPairLeft))
    (f.comp (sumDiagIn.comp sumPairRight)) hx hs
  exact ⟨he, actual_diagonal_add f (fun z => DFunLike.congr_fun he z)⟩

end Q473.Legendre473
