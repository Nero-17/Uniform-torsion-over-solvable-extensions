import Legendre473TranslatePointEval

noncomputable section
namespace Q473.Legendre473
open CategoryTheory AlgebraicGeometry Q473.Variety Q473Plus.Lie
open scoped Classical
set_option backward.isDefEq.respectTransparency false
variable {K : Type} [Field K] [Algebra ℚ K] [CharZero K]

theorem translatedInfinityMorphism_actual (u v : K)
    (h : v^2 = u*(1-u)*(1-3*u)) :
    translateInfinityMorphism u v h =
      (fieldPoint (some (translatedInfinityFinite u v h))).left := by
  rfl

theorem translatedInfinityMorphism_pointEquiv (u v : K)
    (h : v^2 = u*(1-u)*(1-3*u)) :
    translateInfinityMorphism u v h =
      (fieldPoint ((pointEquiv K).symm (pointEquiv K (reciprocalInfinityInput u v h) +
        pointEquiv K (some (translateTwoTorsion K))))).left := by
  rw [← translatedInfinityFinite_point u v h, Equiv.symm_apply_apply,
    translatedInfinityMorphism_actual]

theorem translatedInfinityMorphism_pair (u v w z : K)
    (h : v^2 = u*(1-u)*(1-3*u)) (k : z^2 = w*(1-w)*(1-3*w))
    (p q : fieldSource K ⟶ fieldTarget)
    (hp : p.left = translateInfinityMorphism u v h)
    (hq : q.left = translateInfinityMorphism w z k) :
    pointEquiv K ((fieldPointEquiv K).symm p) +
      pointEquiv K ((fieldPointEquiv K).symm q) =
    pointEquiv K (reciprocalInfinityInput u v h) +
      pointEquiv K (reciprocalInfinityInput w z k) := by
  have ep : p = fieldPoint (some (translatedInfinityFinite u v h)) :=
    Over.OverMorphism.ext (hp.trans (translatedInfinityMorphism_actual u v h))
  have eq : q = fieldPoint (some (translatedInfinityFinite w z k)) :=
    Over.OverMorphism.ext (hq.trans (translatedInfinityMorphism_actual w z k))
  rw [ep, eq]
  change pointEquiv K ((fieldPointEquiv K).symm
      (fieldPointEquiv K (some (translatedInfinityFinite u v h)))) +
    pointEquiv K ((fieldPointEquiv K).symm
      (fieldPointEquiv K (some (translatedInfinityFinite w z k)))) = _
  rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply,
    translatedInfinityFinite_point, translatedInfinityFinite_point,
    double_translate_cancel _ _ _ translateTwoTorsion_double]

end Q473.Legendre473
