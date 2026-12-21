import Legendre473CommonValueGlue
import Legendre473ActualPlusUnique

noncomputable section
namespace Q473.Legendre473
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped Classical
set_option backward.isDefEq.respectTransparency false

theorem unique_actual_addition_of_local_values {ι : Type}
    (U : ι → pairOpenSource.left.Opens) (hU : (⨆ i, U i) = ⊤)
    (charts : ∀ i, ∃ f : (U i).toScheme ⟶ fieldTarget.left,
      f ≫ fieldTarget.hom = (U i).ι ≫ pairOpenSource.hom ∧
      ∀ (L : Type) [Field L] [Algebra ℚ L] [CharZero L]
        (p q : Option (FinitePoint L)) (a : (fieldSource L).left ⟶ (U i).toScheme),
        a ≫ (U i).ι = (prod.lift (fieldPoint p) (fieldPoint q)).left →
        a ≫ f =
          (fieldPoint ((pointEquiv L).symm (pointEquiv L p + pointEquiv L q))).left) :
    ∃! plus : pairOpenSource ⟶ fieldTarget, ActualPairAddition plus := by
  obtain ⟨plus, hplus⟩ := actual_addition_of_local_values U hU charts
  exact ⟨plus, hplus, fun other hother => actualPlusUnique other plus hother hplus⟩

end Q473.Legendre473