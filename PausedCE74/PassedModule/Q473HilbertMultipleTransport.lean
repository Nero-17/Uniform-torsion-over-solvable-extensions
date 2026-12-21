import HilbertMultiplication

namespace Q473Plus.Effect.Payload.HilbertGroup
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

theorem multiple_transport473 {A B S : Scheme.{0}} {h : A ⟶ S} {k : B ⟶ S}
    (a : pullback h h ⟶ A) (ha : a ≫ h = pullback.fst h h ≫ h)
    (e : S ⟶ A) (he : e ≫ h = 𝟙 S)
    (b : pullback k k ⟶ B) (hb : b ≫ k = pullback.fst k k ≫ k)
    (z : S ⟶ B) (hz : z ≫ k = 𝟙 S)
    (f : A ⟶ B) (hf : f ≫ k = h)
    (zero : e ≫ f = z)
    (add : ∀ x y : Point h h,
      (sum a ha x y).val ≫ f =
        (sum b hb ⟨x.val ≫ f, by rw [Category.assoc, hf, x.property]⟩
          ⟨y.val ≫ f, by rw [Category.assoc, hf, y.property]⟩).val)
    (n : ℕ) :
    (multiplication a ha e he n).val ≫ f = f ≫ (multiplication b hb z hz n).val := by
  have step (x : Point h h) (r : ℕ) :
      (multiple a ha e he x r).val ≫ f =
        (multiple b hb z hz (⟨x.val ≫ f, by rw [Category.assoc, hf, x.property]⟩ : Point k h) r).val := by
    induction r with
    | zero =>
      change (h ≫ e) ≫ f = h ≫ z
      rw [Category.assoc, zero]
    | succ r ih =>
      simp only [multiple]
      rw [add]
      have eq : (⟨(multiple a ha e he x r).val ≫ f,
          by rw [Category.assoc, hf, (multiple a ha e he x r).property]⟩ : Point k h) =
          multiple b hb z hz (⟨x.val ≫ f, by rw [Category.assoc, hf, x.property]⟩ : Point k h) r :=
        Subtype.ext ih
      rw [eq]
  have result := step ⟨𝟙 A, Category.id_comp h⟩ n
  have test : (⟨(𝟙 A) ≫ f, by rw [Category.id_comp, hf]⟩ : Point k h) =
      ⟨f, hf⟩ := Subtype.ext (Category.id_comp f)
  change (multiplication a ha e he n).val ≫ f =
    (multiple b hb z hz (⟨(𝟙 A) ≫ f, by rw [Category.id_comp, hf]⟩ : Point k h) n).val at result
  rw [test] at result
  exact result.trans (multiplication_apply b hb z hz n (⟨f, hf⟩ : Point k h)).symm

end Q473Plus.Effect.Payload.HilbertGroup
