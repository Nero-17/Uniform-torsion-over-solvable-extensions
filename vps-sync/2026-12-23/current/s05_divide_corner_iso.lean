import Mathlib

open CategoryTheory
namespace Q473.DivideCorner

variable {C : Type*} [Category C] [Preadditive C] {A X : C}
    (i : A ⟶ X) (p : X ⟶ A)

def compress : (X ⟶ X) →+ (X ⟶ X) where
  toFun x := (p ≫ i) ≫ x ≫ (p ≫ i)
  map_zero' := by simp
  map_add' := by
    intro x y
    simp only [Preadditive.add_comp, Preadditive.comp_add]

variable (h : i ≫ p = 𝟙 A)
include h

theorem retract (a : (A ⟶ A)) : i ≫ (p ≫ a ≫ i) ≫ p = a := by
  have cancel (f : A ⟶ A) : i ≫ p ≫ f = f := by
    rw [← Category.assoc, h, Category.id_comp]
  simp only [Category.assoc, cancel, h, Category.comp_id]

theorem in_image (a : (A ⟶ A)) : p ≫ a ≫ i ∈ (compress i p).range := by
  refine ⟨p ≫ a ≫ i, ?_⟩
  change (p ≫ i) ≫ (p ≫ a ≫ i) ≫ (p ≫ i) = p ≫ a ≫ i
  have cancel (f : A ⟶ X) : i ≫ p ≫ f = f := by
    rw [← Category.assoc, h, Category.id_comp]
  simp only [Category.assoc, cancel]

theorem recover (x : (compress i p).range) :
    p ≫ (i ≫ x.val ≫ p) ≫ i = x.val := by
  obtain ⟨x, y, hy⟩ := x
  change (p ≫ i) ≫ y ≫ (p ≫ i) = x at hy
  subst x
  have cancel (f : A ⟶ X) : i ≫ p ≫ f = f := by
    rw [← Category.assoc, h, Category.id_comp]
  simp only [Category.assoc, cancel]

omit h in
theorem compression_formula (x : (X ⟶ X)) :
    compress i p x = (p ≫ i) ≫ x ≫ (p ≫ i) := rfl

def cornerAdd (hs : i ≫ p = 𝟙 A) : (A ⟶ A) ≃+ (compress i p).range where
  toFun a := ⟨p ≫ a ≫ i, in_image i p hs a⟩
  invFun x := i ≫ x.val ≫ p
  left_inv := retract i p hs
  right_inv x := Subtype.ext (recover i p hs x)
  map_add' a b := by
    apply Subtype.ext
    change p ≫ (a + b) ≫ i = (p ≫ a ≫ i) + (p ≫ b ≫ i)
    rw [Preadditive.add_comp, Preadditive.comp_add]

def corner (hs : i ≫ p = 𝟙 A) : (A ⟶ A) ≃ₗ[ℤ] (compress i p).range :=
  (cornerAdd i p hs).toIntLinearEquiv

theorem corner_mul (a b : (A ⟶ A)) :
    (corner i p h (b ≫ a)).val = (corner i p h b).val ≫ (corner i p h a).val := by
  change p ≫ (b ≫ a) ≫ i = (p ≫ b ≫ i) ≫ (p ≫ a ≫ i)
  have hc : i ≫ p ≫ a ≫ i = a ≫ i := by
    rw [← Category.assoc, h, Category.id_comp]
  simp only [Category.assoc, hc]

#print axioms corner_mul
end Q473.DivideCorner
