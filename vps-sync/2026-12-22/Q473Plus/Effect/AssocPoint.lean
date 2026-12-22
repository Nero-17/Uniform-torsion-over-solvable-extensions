import Mathlib.CategoryTheory.Limits.Shapes.BinaryProducts

open CategoryTheory CategoryTheory.Limits

namespace Q473Plus

universe v u

theorem assoc_of_detecting_points {C : Type u} [Category.{v} C] [HasBinaryProducts C]
    {T X : C} (mul : X ⨯ X ⟶ X)
    (detect : ∀ f g : (X ⨯ X) ⨯ X ⟶ X, (∀ t : T ⟶ (X ⨯ X) ⨯ X, t ≫ f = t ≫ g) → f = g)
    (assoc : ∀ x y z : T ⟶ X,
      prod.lift (prod.lift x y ≫ mul) z ≫ mul =
      prod.lift x (prod.lift y z ≫ mul) ≫ mul) :
    prod.lift (prod.fst ≫ mul) (prod.snd : (X ⨯ X) ⨯ X ⟶ X) ≫ mul =
    prod.lift (prod.fst ≫ prod.fst)
      (prod.lift (prod.fst ≫ prod.snd) prod.snd ≫ mul) ≫ mul := by
  apply detect
  intro t
  have h : prod.lift (t ≫ prod.fst ≫ prod.fst) (t ≫ prod.fst ≫ prod.snd) =
      t ≫ prod.fst := by
    apply prod.hom_ext <;> simp
  have ha := assoc (t ≫ prod.fst ≫ prod.fst) (t ≫ prod.fst ≫ prod.snd) (t ≫ prod.snd)
  rw [h] at ha
  simpa only [← Category.assoc, prod.comp_lift] using ha

end Q473Plus

