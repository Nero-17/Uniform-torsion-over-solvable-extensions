import Legendre473TranslateLocalDecode
import Legendre473ActualSumGlobal

namespace Q473.Legendre473.SumOverlap
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped Classical
set_option backward.isDefEq.respectTransparency false

variable {K R : Type} [Field K] [Algebra ℚ K] [CharZero K] [CommRing R]

theorem translated_sum_global
    (a : R →+* K) (u v w z : R)
    (h : v^2 = u*(1-u)*(1-3*u)) (k : z^2 = w*(1-w)*(1-3*w))
    (f : sumPairOpen →ₐ[ℚ] K)
    (plus : fieldTarget ⨯ fieldTarget ⟶ fieldTarget)
    {T : Over (Spec (CommRingCat.of ℚ))}
    (t : fieldSource K ⟶ T) (l r s : T ⟶ fieldTarget)
    (hl : t ≫ l = fieldChart (f.comp left))
    (hr : t ≫ r = fieldChart (f.comp right))
    (hs : t ≫ s = fieldChart (f.comp sumPairEval))
    (hglobal : prod.lift l r ≫ plus = s)
    (hp : finiteEquiv K (f.comp left) = translatedInfinityFinite (a u) (a v)
      (translatedLocalEquation a u v h))
    (hq : finiteEquiv K (f.comp right) = translatedInfinityFinite (a w) (a z)
      (translatedLocalEquation a w z k)) :
    t ≫ s = fieldPoint ((pointEquiv K).symm
      (pointEquiv K (reciprocalInfinityInput (a u) (a v)
        (translatedLocalEquation a u v h)) +
       pointEquiv K (reciprocalInfinityInput (a w) (a z)
        (translatedLocalEquation a w z k)))) := by
  have he := actual_sum_global f plus t l r s hl hr hs hglobal
  dsimp only at he
  rw [← hglobal, ← sum_pair_restrict, hl, hr]
  rw [← translatedLocalPair a u v w z h k, ← hp, ← hq, ← he]
  have hc (g : Chart false →ₐ[ℚ] K) :
      fieldChart g = fieldPoint (some (finiteEquiv K g)) := by
    change fieldChart g = fieldChart ((finiteEquiv K).symm (finiteEquiv K g))
    rw [Equiv.symm_apply_apply]
  rw [hc (f.comp left), hc (f.comp right)]

end Q473.Legendre473.SumOverlap
