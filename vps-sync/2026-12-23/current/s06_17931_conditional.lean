import Mathlib

open CategoryTheory

namespace Q473Plus

theorem quotient_reverse_composite_17931 {C : Type*} [Category C] [Preadditive C]
    {A B : C} (q : A ⟶ B) [Epi q] (q' : B ⟶ A) (ℓ n : ℕ)
    (h : q ≫ q' = (ℓ ^ n) • 𝟙 A) :
    q' ≫ q = (ℓ ^ n) • 𝟙 B := by
  apply (cancel_epi q).mp
  rw [← Category.assoc, h, Preadditive.nsmul_comp, Preadditive.comp_nsmul,
    Category.id_comp, Category.comp_id]

end Q473Plus
