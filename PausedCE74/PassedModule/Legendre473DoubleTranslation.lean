import Legendre473TranslatePoint

noncomputable section
namespace Q473.Legendre473
open Q473Plus.Lie
open scoped Classical

variable {K : Type} [Field K] [Algebra ℚ K] [CharZero K]

theorem translated_pair_add (u v w z : K)
    (hu : u ≠ 0) (hw : w ≠ 0)
    (hv : v^2 = u*(1-u)*(1-3*u))
    (hz : z^2 = w*(1-w)*(1-3*w))
    (hp : (terminal19Curve.baseChange K).toAffine.Nonsingular (1/u) (v/u^2))
    (hq : (terminal19Curve.baseChange K).toAffine.Nonsingular (1/w) (z/w^2))
    (ht : (terminal19Curve.baseChange K).toAffine.Nonsingular 0 0)
    (h2 : WeierstrassCurve.Affine.Point.some _ _ ht +
      WeierstrassCurve.Affine.Point.some _ _ ht = 0) :
    ∃ (hp' : (terminal19Curve.baseChange K).toAffine.Nonsingular (3*u) (-3*v))
      (hq' : (terminal19Curve.baseChange K).toAffine.Nonsingular (3*w) (-3*z)),
      WeierstrassCurve.Affine.Point.some _ _ hp' +
        WeierstrassCurve.Affine.Point.some _ _ hq' =
      WeierstrassCurve.Affine.Point.some _ _ hp +
        WeierstrassCurve.Affine.Point.some _ _ hq := by
  obtain ⟨hp', ep⟩ := translate_zero_reciprocal u v hu hv hp ht
  obtain ⟨hq', eq⟩ := translate_zero_reciprocal w z hw hz hq ht
  exact ⟨hp', hq', by rw [← ep, ← eq, double_translate_cancel _ _ _ h2]⟩

end Q473.Legendre473
