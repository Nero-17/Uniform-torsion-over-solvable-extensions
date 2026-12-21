import Legendre473TranslateInfinity
import Legendre473ActualPairVariety
import Legendre473AddPoints

noncomputable section
namespace Q473.Legendre473
open Q473Plus.Lie
open scoped Classical
variable {K : Type} [Field K] [Algebra ℚ K] [CharZero K]

def translateTwoTorsion (K : Type) [Field K] : FinitePoint K :=
  ⟨(0, 0), by norm_num⟩

theorem translateTwoTorsion_double :
    pointEquiv K (some (translateTwoTorsion K)) +
      pointEquiv K (some (translateTwoTorsion K)) = 0 := by
  have h : FinitePoint.flip (translateTwoTorsion K) =
      translateTwoTorsion K := by
    apply Subtype.ext
    exact Prod.ext rfl (neg_zero : -(0 : K) = 0)
  have hn := actual_point_flip K (translateTwoTorsion K)
  rw [h] at hn
  exact eq_neg_iff_add_eq_zero.mp hn

theorem translateBoth_cancel (p q p' q' : Option (FinitePoint K))
    (hp : pointEquiv K p' =
      pointEquiv K p + pointEquiv K (some (translateTwoTorsion K)))
    (hq : pointEquiv K q' =
      pointEquiv K q + pointEquiv K (some (translateTwoTorsion K))) :
    (pointEquiv K).symm (pointEquiv K p' + pointEquiv K q') =
      (pointEquiv K).symm (pointEquiv K p + pointEquiv K q) := by
  rw [hp, hq, double_translate_cancel _ _ _ translateTwoTorsion_double]

theorem translate_zero_reciprocal (u v : K) (hu : u ≠ 0)
    (hv : v ^ 2 = u * (1 - u) * (1 - 3 * u))
    (hp : (terminal19Curve.baseChange K).toAffine.Nonsingular
      (1 / u) (v / u ^ 2))
    (ht : (terminal19Curve.baseChange K).toAffine.Nonsingular 0 0) :
    ∃ h : (terminal19Curve.baseChange K).toAffine.Nonsingular (3 * u) (-3 * v),
      WeierstrassCurve.Affine.Point.some _ _ hp +
        WeierstrassCurve.Affine.Point.some _ _ ht =
        WeierstrassCurve.Affine.Point.some _ _ h := by
  apply secant_add_some (s := v / u) hp ht
  · simpa using div_ne_zero (one_ne_zero : (1 : K) ≠ 0) hu
  · field_simp <;> ring
  · rw [div_pow, hv]
    field_simp <;> ring
  · field_simp <;> ring

end Q473.Legendre473
