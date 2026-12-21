import Legendre473SignCheck
import Legendre473ActualFieldCheck

noncomputable section
namespace Q473.Legendre473
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Q473Plus.Lie WeierstrassCurve
open scoped Classical
local instance : terminal19Curve.IsElliptic := ⟨terminal19_curve_smooth⟩
set_option backward.isDefEq.respectTransparency false

theorem sign_actual_flip {L : Type} [Field L] [Algebra ℚ L] [CharZero L]
    (p : FinitePoint L) :
    pointEquiv L (some (FinitePoint.flip p)) = -pointEquiv L (some p) := by
  simp only [pointEquiv, Equiv.coe_fn_mk, Affine.Point.neg_some, Affine.Point.some.injEq]
  simp [FinitePoint.flip, Affine.negY, terminal19Curve, WeierstrassCurve.baseChange,
    WeierstrassCurve.map]

theorem sign_actual_check (plus : fieldTarget ⨯ fieldTarget ⟶ fieldTarget)
    (hadd : ∀ (L : Type) [Field L] [Algebra ℚ L] [CharZero L]
      (p q : Option (FinitePoint L)), pointEquiv L ((fieldPointEquiv L).symm
        (prod.lift (fieldPoint p) (fieldPoint q) ≫ plus)) = pointEquiv L p + pointEquiv L q) :
    Q473.Variety.Law.FieldCheck (pairOperations plus signOver infinityOrigin) := by
  apply sign_field_check
  intro L _ _
  letI : CharZero L := ⟨by
    intro m n h
    apply Nat.cast_injective (R := ℚ)
    apply (algebraMap ℚ L).injective
    simpa only [map_natCast] using h⟩
  exact ⟨_, inferInstanceAs (AddCommGroup (terminal19Curve.baseChange L).toAffine.Point),
    pointEquiv L, (pointEquiv L).injective, rfl, sign_actual_flip, hadd L⟩

end Q473.Legendre473
