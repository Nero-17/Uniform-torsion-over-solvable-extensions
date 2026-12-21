import Legendre473ConnectedVariety
import Legendre473SignCheck
import Legendre473ActualFieldCheck

noncomputable section
namespace Q473.Legendre473
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Q473.Variety Q473Plus.Lie
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000

theorem actual_point_flip (L : Type) [Field L] [Algebra ℚ L] [CharZero L]
    (p : FinitePoint L) :
    pointEquiv L (some (FinitePoint.flip p)) = -pointEquiv L (some p) := by
  simp [pointEquiv, FinitePoint.flip, WeierstrassCurve.Affine.Point.neg_some,
    WeierstrassCurve.Affine.negY, terminal19Curve, WeierstrassCurve.baseChange,
    WeierstrassCurve.map]

variable (plus : fieldTarget ⨯ fieldTarget ⟶ fieldTarget)

def ActualPairAddition : Prop :=
  ∀ (L : Type) [Field L] [Algebra ℚ L] [CharZero L] (p q : Option (FinitePoint L)),
    pointEquiv L ((fieldPointEquiv L).symm
      (prod.lift (fieldPoint p) (fieldPoint q) ≫ plus)) =
      pointEquiv L p + pointEquiv L q

theorem actual_pair_check (ha : ActualPairAddition plus) :
    Law.FieldCheck (pairOperations plus signOver infinityOrigin) := by
  apply sign_field_check plus
  intro L inst alg
  letI : CharZero L := ⟨by
    intro m n h
    apply Nat.cast_injective (R := ℚ)
    apply (algebraMap ℚ L).injective
    simpa only [map_natCast] using h⟩
  exact ⟨_, inferInstanceAs (AddCommGroup (terminal19Curve.baseChange L).toAffine.Point),
    pointEquiv L, (pointEquiv L).injective, rfl, actual_point_flip L, ha L⟩

def actualPairVariety (ha : ActualPairAddition plus) : AbelianVariety ℚ :=
  legendreVarietyOfLaw (pairOperations plus signOver infinityOrigin)
    (actual_pair_check plus ha)

theorem actualPairVariety_dim (ha : ActualPairAddition plus) :
    (actualPairVariety plus ha).dim = 1 := rfl

theorem actualPairVariety_obj (ha : ActualPairAddition plus) :
    (actualPairVariety plus ha).obj = legendreObject := rfl

end Q473.Legendre473
