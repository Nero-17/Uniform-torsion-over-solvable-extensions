import Mathlib

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open CategoryTheory.MonoidalCategory CategoryTheory.CartesianMonoidalCategory
open CategoryTheory.MonObj

namespace Q473.OverPoints1240

noncomputable section
universe u
variable {S : Scheme.{u}} (T A : Over S) [CommGrpObj A]

/-- Write the canonical commutative group of points additively. -/
def pointsAddCommGroup : AddCommGroup (T ⟶ A) := by
  letI : CommGroup (T ⟶ A) := CategoryTheory.Hom.commGroup
  exact (inferInstance : AddCommGroup (Additive (T ⟶ A)))

attribute [local instance] pointsAddCommGroup

variable {T A}

theorem lift_mul (a b : T ⟶ A) :
    CartesianMonoidalCategory.lift a b ≫ μ[A] = a + b := rfl

/-- Express the same group law on the chosen categorical product. -/
def productLaw (A : Over S) [CommGrpObj A] : Limits.prod A A ⟶ A :=
  CartesianMonoidalCategory.lift Limits.prod.fst Limits.prod.snd ≫ μ[A]

theorem prod_lift_add (a b : T ⟶ A) :
    Limits.prod.lift a b ≫ productLaw A = a + b := by
  rw [productLaw, ← Category.assoc, CartesianMonoidalCategory.comp_lift,
    Limits.prod.lift_fst, Limits.prod.lift_snd]
  exact lift_mul a b

theorem zero_point : (0 : T ⟶ A) = toUnit T ≫ η[A] := rfl

end
end Q473.OverPoints1240
