import Legendre473TranslatePointEval
noncomputable section
namespace Q473.Legendre473
open scoped Classical
variable {K : Type} [Field K] [Algebra ℚ K] [CharZero K]

def translatedCubicPrincipal (p q : FinitePoint K) : K :=
  let c := p.val.1^2 + p.val.1*q.val.1 + q.val.1^2 - 4*(p.val.1 + q.val.1) + 3
  c * (c^2 + (4 - p.val.1 - q.val.1)*(p.val.2 + q.val.2)^2)

theorem translatedCubicOrigin :
    translatedCubicPrincipal (translatedInfinityFinite (0 : K) 0 (by ring))
      (translatedInfinityFinite (0 : K) 0 (by ring)) = 27 := by
  unfold translatedCubicPrincipal translatedInfinityFinite
  norm_num

theorem translatedCubicOriginOpen :
    IsUnit (translatedCubicPrincipal (translatedInfinityFinite (0 : K) 0 (by ring))
      (translatedInfinityFinite (0 : K) 0 (by ring))) := by
  rw [translatedCubicOrigin, isUnit_iff_ne_zero]
  norm_num

theorem translatedCubicSumRestore (u v w z : K)
    (h : v^2 = u*(1-u)*(1-3*u)) (k : z^2 = w*(1-w)*(1-3*w)) :
    pointEquiv K (some (translatedInfinityFinite u v h)) +
      pointEquiv K (some (translatedInfinityFinite w z k)) =
    pointEquiv K (reciprocalInfinityInput u v h) +
      pointEquiv K (reciprocalInfinityInput w z k) :=
  (pointEquiv K).symm.injective (translatedInfinityPair_eval u v w z h k)
end Q473.Legendre473
