import Legendre473TranslateLocalDecode
import Legendre473ActualSumLocal

namespace Q473.Legendre473.SumOverlap
open CategoryTheory AlgebraicGeometry
open scoped Classical
set_option backward.isDefEq.respectTransparency false

variable {K R : Type} [Field K] [Algebra ℚ K] [CharZero K] [CommRing R]

theorem translated_sum_local
    (e : R →+* K) (u v w z : R)
    (h : v^2 = u*(1-u)*(1-3*u)) (k : z^2 = w*(1-w)*(1-3*w))
    (f : sumPairOpen →ₐ[ℚ] K)
    (hp : finiteEquiv K (f.comp left) = translatedInfinityFinite (e u) (e v)
      (translatedLocalEquation e u v h))
    (hq : finiteEquiv K (f.comp right) = translatedInfinityFinite (e w) (e z)
      (translatedLocalEquation e w z k)) :
    fieldChart (f.comp sumPairEval) = fieldPoint ((pointEquiv K).symm
      (pointEquiv K (reciprocalInfinityInput (e u) (e v)
        (translatedLocalEquation e u v h)) +
       pointEquiv K (reciprocalInfinityInput (e w) (e z)
        (translatedLocalEquation e w z k)))) := by
  rw [← translatedLocalPair e u v w z h k, ← hp, ← hq]
  exact actual_sum_local_chart f

end Q473.Legendre473.SumOverlap
