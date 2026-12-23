import Mathlib

namespace Q473.CE74.Corner1623B

open CategoryTheory

/-- The fourth power of A times its dual fits the fixed table. -/
theorem table_bound (g : ℕ) : 4 * (g + g) ≤ 16 * g := by omega

variable {C : Type*} [Category C] [Preadditive C] {A Z : C}
variable (i : A ⟶ Z) (p : Z ⟶ A)

/-- Z is the Zarhin fourth power, i and p the first inclusion and projection.
Products in its endomorphism ring are written in composition order, so
x in eR has the form r ≫ e. -/
def extend (a : A ⟶ A) : Z ⟶ Z := p ≫ a ≫ i

theorem corner (split : i ≫ p = 𝟙 A) :
    (i ≫ p = 𝟙 A) ∧ ((p ≫ i) ≫ (p ≫ i) = p ≫ i) ∧
    Function.Injective (extend i p) ∧
    (∀ x : Z ⟶ Z, (∃ a, extend i p a = x) ↔
      ∃ r : Z ⟶ Z, (p ≫ i) ≫ r ≫ (p ≫ i) = x) ∧
    (∀ a b, extend i p (a + b) = extend i p a + extend i p b) ∧
    (∀ a b, extend i p (a ≫ b) = extend i p a ≫ extend i p b) ∧
    extend i p (𝟙 A) = p ≫ i := by
  have cancel (f : A ⟶ Z) : i ≫ p ≫ f = f := by
    rw [← Category.assoc, split, Category.id_comp]
  have back (a : A ⟶ A) : i ≫ extend i p a ≫ p = a := by
    simp [extend, Category.assoc, split]
    <;> rw [← Category.assoc, split, Category.id_comp]
  refine ⟨split, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [Category.assoc, cancel]
  · intro a b h
    rw [← back a, h, back]
  · intro x
    constructor
    · rintro ⟨a, rfl⟩
      exact ⟨extend i p a, by simp [extend, Category.assoc, cancel]⟩
    · rintro ⟨r, rfl⟩
      exact ⟨i ≫ r ≫ p, by simp [extend, Category.assoc]⟩
  · intro a b
    simp [extend, Preadditive.add_comp, Preadditive.comp_add]
  · intro a b
    simp [extend, Category.assoc, cancel]
  · simp [extend]

section Evaluation

variable {R : Type*} [Ring R] (e : R)

/-- Right linearity on eR, expressed using representatives in R. -/
def RightEnd (f : R → R) : Prop :=
  (∀ x, e * x = x → e * f x = f x) ∧
  (∀ x y, e * x = x → e * y = y → f (x + y) = f x + f y) ∧
  (∀ x r, e * x = x → f (x * r) = f x * r)

theorem evaluation (he : e * e = e) (f : R → R) (hf : RightEnd e f) :
    (∃ r, e * r * e = f e) ∧
    ∃! a : R, e * a * e = a ∧ ∀ x, e * x = x → f x = a * x := by
  have right : f e * e = f e := (hf.2.2 e e he).symm.trans (congrArg f he)
  have fixed : e * f e * e = f e := by rw [hf.1 e he, right]
  refine ⟨⟨f e, fixed⟩, f e, ⟨fixed, ?_⟩, ?_⟩
  · intro x hx
    exact (congrArg f hx).symm.trans (hf.2.2 e x he)
  · rintro a ⟨ha, h⟩
    have ae : a * e = a := by
      calc
        a * e = (e * a * e) * e := congrArg (fun t => t * e) ha.symm
        _ = a := by rw [mul_assoc (e * a), he, ha]
    exact ae.symm.trans (h e he).symm

theorem inverseEvaluation (he : e * e = e) (a : R) (ha : e * a * e = a) :
    RightEnd e (fun x => a * x) ∧ a * e = a := by
  have ea : e * a = a := by
    calc
      e * a = e * (e * a * e) := congrArg (fun t => e * t) ha.symm
      _ = a := by rw [← mul_assoc, ← mul_assoc, he, ha]
  refine ⟨⟨?_, fun x y _ _ => mul_add a x y, fun x r _ => (mul_assoc a x r).symm⟩, ?_⟩
  · intro x _
    exact (mul_assoc e a x).symm.trans (congrArg (fun t => t * x) ea)
  · rwa [ea] at ha

theorem evaluation_operations (he : e * e = e) (f g : R → R)
    (hf : RightEnd e f) (hg : RightEnd e g) :
    (fun x => f x + g x) e = f e + g e ∧ f (g e) = f e * g e ∧
    (fun x : R => x) e = e := by
  exact ⟨rfl, (congrArg f (hg.1 e he)).symm.trans (hf.2.2 e (g e) he), rfl⟩

end Evaluation
end Q473.CE74.Corner1623B
