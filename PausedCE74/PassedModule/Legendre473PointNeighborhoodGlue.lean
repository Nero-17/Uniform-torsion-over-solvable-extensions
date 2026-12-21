import Legendre473CommonValueUnique

noncomputable section
namespace Q473.Legendre473
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped Classical
set_option backward.isDefEq.respectTransparency false

def addition_chart_value (V : pairOpenSource.left.Opens) : Prop :=
  ∃ f : V.toScheme ⟶ fieldTarget.left,
    f ≫ fieldTarget.hom = V.ι ≫ pairOpenSource.hom ∧
    ∀ (L : Type) [Field L] [Algebra ℚ L] [CharZero L]
      (p q : Option (FinitePoint L)) (a : (fieldSource L).left ⟶ V.toScheme),
      a ≫ V.ι = (prod.lift (fieldPoint p) (fieldPoint q)).left →
      a ≫ f = (fieldPoint ((pointEquiv L).symm
        (pointEquiv L p + pointEquiv L q))).left

theorem unique_addition_from_neighborhoods
    (h : ∀ x : pairOpenSource.left, ∃ V : pairOpenSource.left.Opens,
      x ∈ V ∧ addition_chart_value V) :
    ∃! plus : pairOpenSource ⟶ fieldTarget, ActualPairAddition plus := by
  classical
  choose V hmem hval using h
  refine unique_actual_addition_of_local_values V ?_ (fun i => hval i)
  apply top_unique
  intro x _
  exact (show V x ≤ ⨆ y, V y from le_iSup V x) (hmem x)

end Q473.Legendre473
