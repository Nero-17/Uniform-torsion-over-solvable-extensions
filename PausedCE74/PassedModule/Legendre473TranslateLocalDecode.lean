import Legendre473TranslatePointEval

noncomputable section
namespace Q473.Legendre473
open CategoryTheory AlgebraicGeometry Q473.Variety Q473Plus.Lie
open scoped Classical
variable {R K : Type} [CommRing R] [Field K] [Algebra ℚ K] [CharZero K]

theorem translatedLocalEquation (a : R →+* K) (u v : R)
    (h : v^2 = u*(1-u)*(1-3*u)) :
    (a v)^2 = a u*(1-a u)*(1-3*a u) := by
  simpa only [map_pow, map_mul, map_sub, map_one, map_ofNat] using congrArg a h

theorem translatedLocalPair (a : R →+* K) (u v w z : R)
    (h : v^2 = u*(1-u)*(1-3*u)) (k : z^2 = w*(1-w)*(1-3*w)) :
    pointEquiv K (some (translatedInfinityFinite (a u) (a v)
      (translatedLocalEquation a u v h))) +
    pointEquiv K (some (translatedInfinityFinite (a w) (a z)
      (translatedLocalEquation a w z k))) =
    pointEquiv K (reciprocalInfinityInput (a u) (a v)
      (translatedLocalEquation a u v h)) +
    pointEquiv K (reciprocalInfinityInput (a w) (a z)
      (translatedLocalEquation a w z k)) := by
  apply (pointEquiv K).symm.injective
  exact translatedInfinityPair_eval _ _ _ _ (translatedLocalEquation a u v h)
    (translatedLocalEquation a w z k)

end Q473.Legendre473

