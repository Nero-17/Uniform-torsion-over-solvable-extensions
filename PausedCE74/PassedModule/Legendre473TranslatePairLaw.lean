import Legendre473TranslatePointEval

noncomputable section
namespace Q473.Legendre473
open scoped Classical
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Q473.Variety Q473Plus.Lie
variable {K : Type} [Field K] [Algebra ℚ K] [CharZero K]

theorem translated_pair_law_iff (plus : fieldTarget ⨯ fieldTarget ⟶ fieldTarget)
    (u v w z : K) (h : v^2 = u*(1-u)*(1-3*u)) (k : z^2 = w*(1-w)*(1-3*w)) :
    (pointEquiv K ((fieldPointEquiv K).symm
      (prod.lift (fieldPoint (reciprocalInfinityInput u v h))
        (fieldPoint (reciprocalInfinityInput w z k)) ≫ plus)) =
      pointEquiv K (reciprocalInfinityInput u v h) +
        pointEquiv K (reciprocalInfinityInput w z k)) ↔
    (pointEquiv K ((fieldPointEquiv K).symm
      (prod.lift (fieldPoint (reciprocalInfinityInput u v h))
        (fieldPoint (reciprocalInfinityInput w z k)) ≫ plus)) =
      pointEquiv K (some (translatedInfinityFinite u v h)) +
        pointEquiv K (some (translatedInfinityFinite w z k))) := by
  rw [translatedInfinityFinite_point u v h, translatedInfinityFinite_point w z k,
    double_translate_cancel _ _ _ (translateTwoTorsion_double (K := K))]

end Q473.Legendre473
