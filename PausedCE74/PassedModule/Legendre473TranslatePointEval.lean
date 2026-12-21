import Legendre473TranslatePoint

noncomputable section
namespace Q473.Legendre473
open CategoryTheory AlgebraicGeometry Q473.Variety Q473Plus.Lie
open scoped Classical
set_option backward.isDefEq.respectTransparency false
variable {K : Type} [Field K] [Algebra ℚ K] [CharZero K]

def translatedInfinityFinite (u v : K) (h : v^2 = u*(1-u)*(1-3*u)) :
    FinitePoint K :=
  ⟨(3*u, -3*v), by
    change (-3*v)^2 = (3*u)^3 - 4*(3*u)^2 + 3*(3*u)
    linear_combination 9*h⟩

def reciprocalInfinityInput (u v : K) (h : v^2 = u*(1-u)*(1-3*u)) :
    Option (FinitePoint K) :=
  if hu : u = 0 then none else
    some ⟨(1/u, v/u^2), by
      change (v/u^2)^2 = (1/u)^3 - 4*(1/u)^2 + 3*(1/u)
      rw [div_pow, h]
      field_simp <;> ring⟩

private theorem reciprocal_some_eq (u v : K) (hu : u ≠ 0)
    (h : v^2 = u*(1-u)*(1-3*u))
    (hp : (terminal19Curve.baseChange K).toAffine.Nonsingular (1/u) (v/u^2))
    (ht : (terminal19Curve.baseChange K).toAffine.Nonsingular 0 0)
    (hr : (terminal19Curve.baseChange K).toAffine.Nonsingular (3*u) (-3*v)) :
    WeierstrassCurve.Affine.Point.some _ _ hr =
      WeierstrassCurve.Affine.Point.some _ _ hp +
      WeierstrassCurve.Affine.Point.some _ _ ht := by
  obtain ⟨_, he⟩ := translate_zero_reciprocal u v hu h hp ht
  exact he.symm

theorem translatedInfinityFinite_point (u v : K) (h : v^2 = u*(1-u)*(1-3*u)) :
    pointEquiv K (some (translatedInfinityFinite u v h)) =
      pointEquiv K (reciprocalInfinityInput u v h) +
      pointEquiv K (some (translateTwoTorsion K)) := by
  by_cases hu : u = 0
  · subst u
    have hv : v = 0 := sq_eq_zero_iff.mp (by simpa using h)
    subst v
    have hz : translatedInfinityFinite (0 : K) 0 h = translateTwoTorsion K := by
      apply Subtype.ext
      change (3*(0 : K), -3*(0 : K)) = (0, 0)
      simp
    rw [hz, reciprocalInfinityInput, dif_pos rfl]
    have he : pointEquiv K none = 0 := rfl
    rw [he, zero_add]
  · rw [reciprocalInfinityInput, dif_neg hu]
    apply reciprocal_some_eq u v hu h

theorem translatedInfinityPair_eval (u v w z : K)
    (h : v^2 = u*(1-u)*(1-3*u)) (k : z^2 = w*(1-w)*(1-3*w)) :
    (pointEquiv K).symm (pointEquiv K (some (translatedInfinityFinite u v h)) +
      pointEquiv K (some (translatedInfinityFinite w z k))) =
    (pointEquiv K).symm (pointEquiv K (reciprocalInfinityInput u v h) +
      pointEquiv K (reciprocalInfinityInput w z k)) :=
  translateBoth_cancel _ _ _ _ (translatedInfinityFinite_point u v h)
    (translatedInfinityFinite_point w z k)

theorem translatedInfinityPair_spec {R : Type} [CommRing R]
    (a : R →+* K) (f : Spec (CommRingCat.of R) ⟶ fieldTarget.left)
    (u v w z : K) (h : v^2 = u*(1-u)*(1-3*u)) (k : z^2 = w*(1-w)*(1-3*w))
    (he : Spec.map (CommRingCat.ofHom a) ≫ f =
      (fieldPoint ((pointEquiv K).symm (pointEquiv K (some (translatedInfinityFinite u v h)) +
        pointEquiv K (some (translatedInfinityFinite w z k))))).left) :
    Spec.map (CommRingCat.ofHom a) ≫ f =
      (fieldPoint ((pointEquiv K).symm (pointEquiv K (reciprocalInfinityInput u v h) +
        pointEquiv K (reciprocalInfinityInput w z k)))).left := by
  rw [he, translatedInfinityPair_eval]

end Q473.Legendre473
