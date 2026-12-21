import Legendre473ActualPairVariety

noncomputable section
namespace Q473.Legendre473
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
set_option backward.isDefEq.respectTransparency false

variable (plus : fieldTarget ⨯ fieldTarget ⟶ fieldTarget)

theorem pair_origin_sections
    (hl : prod.lift (terminal.from fieldTarget ≫ infinityOrigin) (𝟙 fieldTarget) ≫
      plus = 𝟙 fieldTarget)
    (hr : prod.lift (𝟙 fieldTarget) (terminal.from fieldTarget ≫ infinityOrigin) ≫
      plus = 𝟙 fieldTarget)
    (L : Type) [Field L] [Algebra ℚ L] (q : Option (FinitePoint L)) :
    prod.lift (fieldPoint (K := L) none) (fieldPoint q) ≫ plus = fieldPoint q ∧
    prod.lift (fieldPoint q) (fieldPoint (K := L) none) ≫ plus = fieldPoint q := by
  have hz : fieldPoint q ≫ (terminal.from fieldTarget ≫ infinityOrigin) =
      fieldPoint (K := L) none := by
    rw [← Category.assoc]
    have ht : fieldPoint q ≫ terminal.from fieldTarget = terminal.from (fieldSource L) :=
      Subsingleton.elim _ _
    rw [ht]
    exact sign_zero_field plus L
  have a : fieldPoint q ≫ prod.lift (terminal.from fieldTarget ≫ infinityOrigin)
      (𝟙 fieldTarget) = prod.lift (fieldPoint (K := L) none) (fieldPoint q) := by
    apply prod.hom_ext <;> simp only [Category.assoc, prod.lift_fst, prod.lift_snd,
      Category.comp_id, hz]
    exact (prod.lift_snd _ _).symm
  have b : fieldPoint q ≫ prod.lift (𝟙 fieldTarget)
      (terminal.from fieldTarget ≫ infinityOrigin) =
      prod.lift (fieldPoint q) (fieldPoint (K := L) none) := by
    apply prod.hom_ext <;> simp only [Category.assoc, prod.lift_fst, prod.lift_snd,
      Category.comp_id, hz]
    exact (prod.lift_fst _ _).symm
  constructor
  · rw [← a, Category.assoc, hl, Category.comp_id]
  · rw [← b, Category.assoc, hr, Category.comp_id]

end Q473.Legendre473
