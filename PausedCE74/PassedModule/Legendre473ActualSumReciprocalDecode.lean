import Legendre473ActualSumReciprocalInput

namespace Q473.Legendre473.SumOverlap
open scoped Classical
open CategoryTheory CategoryTheory.Limits
set_option backward.isDefEq.respectTransparency false
variable {K : Type} [Field K] [Algebra ℚ K]

theorem reciprocal_decode (f : sumPairOpen →ₐ[ℚ] K) (k e : K)
    (hk : cubicDifference (a f) (b f)*k = 1)
    (he : (1+(4-a f-b f)*(t f k)^2)*e = 1) :
    (fieldPointEquiv K).symm (fieldChart (reciprocal f k e hk he)) =
      some (finiteEquiv K (f.comp sumPairEval)) := by
  rw [← actual_sum_field f k e hk he]
  apply (fieldPointEquiv K).injective
  rw [Equiv.apply_symm_apply]
  change fieldChart (f.comp sumPairEval) =
    fieldChart ((finiteEquiv K).symm (finiteEquiv K (f.comp sumPairEval)))
  rw [Equiv.symm_apply_apply]

theorem reciprocal_input_decode (p q : FinitePoint K)
    (hs : p.val.2 + q.val.2 ≠ 0)
    (hD : cubicDifference p.val.1 q.val.1 ≠ 0)
    (hn : 1+(4-p.val.1-q.val.1)*
      ((p.val.2+q.val.2)*(cubicDifference p.val.1 q.val.1)⁻¹)^2 ≠ 0) :
    ∃ (f : sumPairOpen →ₐ[ℚ] K) (k e : K)
      (hk : cubicDifference (a f) (b f)*k = 1)
      (he : (1+(4-a f-b f)*(t f k)^2)*e = 1),
      f.comp left = (finiteEquiv K).symm p ∧
      f.comp right = (finiteEquiv K).symm q ∧
      (fieldPointEquiv K).symm (fieldChart (reciprocal f k e hk he)) =
        some (finiteEquiv K (f.comp sumPairEval)) ∧
      ∀ plus : fieldTarget ⨯ fieldTarget ⟶ fieldTarget,
        prod.lift (fieldPoint (some p)) (fieldPoint (some q)) ≫ plus =
          fieldChart (reciprocal f k e hk he) →
        (fieldPointEquiv K).symm
          (prod.lift (fieldPoint (some p)) (fieldPoint (some q)) ≫ plus) =
          some (finiteEquiv K (f.comp sumPairEval)) := by
  obtain ⟨f, k, e, hk, he, hl, hr, _, _⟩ := actual_sum_input p q hs hD hn
  have h := reciprocal_decode f k e hk he
  refine ⟨f, k, e, hk, he, hl, hr, h, ?_⟩
  intro plus agree
  rw [agree]
  exact h

theorem reciprocal_weierstrass_decode [CharZero K]
    (f : sumPairOpen →ₐ[ℚ] K) (k e : K)
    (hk : cubicDifference (a f) (b f)*k = 1)
    (he : (1+(4-a f-b f)*(t f k)^2)*e = 1)
    (sum : pointEquiv K (some (finiteEquiv K (f.comp sumPairEval))) =
      pointEquiv K (some (finiteEquiv K (f.comp left))) +
      pointEquiv K (some (finiteEquiv K (f.comp right)))) :
    pointEquiv K ((fieldPointEquiv K).symm (fieldChart (reciprocal f k e hk he))) =
      pointEquiv K (some (finiteEquiv K (f.comp left))) +
      pointEquiv K (some (finiteEquiv K (f.comp right))) := by
  rw [reciprocal_decode]
  exact sum

end Q473.Legendre473.SumOverlap
