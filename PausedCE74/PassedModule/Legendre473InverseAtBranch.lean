import Legendre473TwoTorsionField
import Legendre473ActualPairVariety

noncomputable section
namespace Q473.Legendre473
open CategoryTheory AlgebraicGeometry Q473Plus.Lie
open scoped Classical

variable {K : Type} [Field K] [Algebra ℚ K] [CharZero K]

def inverseAtBranch (p : FinitePoint K) (hp : p.val.2 = 0) :
    twoTorsionLocal p.val.1 p.val.1 p.val.2 (-p.val.2) →ₐ[ℚ] K := by
  have hz : p.val.1 * (p.val.1 - 1) * (p.val.1 - 3) = 0 := by
    have he : p.val.2^2 = p.val.1*(p.val.1-1)*(p.val.1-3) := by linear_combination p.property
    rw [← he, hp]; norm_num
  have hu : IsUnit ((AlgHom.id ℚ K) (inverseCubicDiff p.val.1 p.val.1)) :=
    isUnit_iff_ne_zero.mpr (inverseCubicDiff_twoTorsion _ hz)
  let f : inverseSlopeRing p.val.1 p.val.1 →ₐ[ℚ] K :=
    IsLocalization.Away.liftAlgHom (inverseCubicDiff p.val.1 p.val.1) hu
  have hn : IsUnit (f (twoTorsionNorm p.val.1 p.val.1 p.val.2 (-p.val.2))) := by
    simp [twoTorsionNorm, inverseSlopeParam_at_inverse]
  exact IsLocalization.Away.liftAlgHom (twoTorsionNorm p.val.1 p.val.1 p.val.2 (-p.val.2)) hn

theorem inverseAtBranch_none (p : FinitePoint K) (hp : p.val.2 = 0) :
    Spec.map (CommRingCat.ofHom (inverseAtBranch p hp).toRingHom) ≫
      twoTorsionLocalMorphism p.val.1 p.val.1 p.val.2 (-p.val.2)
        (by linear_combination p.property) (by rw [neg_sq]; linear_combination p.property) =
      (fieldPoint (none : Option (FinitePoint K))).left := by
  apply twoTorsionLocalMorphism_none
  simp

theorem inverseAtBranch_pointEquiv (p : FinitePoint K) (hp : p.val.2 = 0) :
    Spec.map (CommRingCat.ofHom (inverseAtBranch p hp).toRingHom) ≫
      twoTorsionLocalMorphism p.val.1 p.val.1 p.val.2 (-p.val.2)
        (by linear_combination p.property) (by rw [neg_sq]; linear_combination p.property) =
      (fieldPoint ((pointEquiv K).symm
        (pointEquiv K (some p) + pointEquiv K (some (FinitePoint.flip p))))).left := by
  have hz : (pointEquiv K).symm
      (pointEquiv K (some p) + pointEquiv K (some (FinitePoint.flip p))) = none := by
    apply (pointEquiv K).injective
    rw [Equiv.apply_symm_apply, actual_point_flip, add_neg_cancel]
    rfl
  rw [hz]
  exact inverseAtBranch_none p hp

end Q473.Legendre473
