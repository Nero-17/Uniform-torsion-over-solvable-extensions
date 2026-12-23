import Mathlib

open CategoryTheory
namespace Q473.Path2934

variable {I C : Type*} [Groupoid C] {B : C} {X : I → C}

def components (p : ∀ i, X i ≅ B) (σ : Equiv.Perm I)
    (f : ∀ i, X i ≅ X (σ i)) : I → (B ≅ B) :=
  fun i => (p i).symm ≪≫ f i ≪≫ p (σ i)

theorem components_id (p : ∀ i, X i ≅ B) :
    components p (Equiv.refl I) (fun i => Iso.refl (X i)) =
      fun _ => Iso.refl B := by
  funext i
  apply Iso.ext
  simp [components]

theorem components_comp (p : ∀ i, X i ≅ B) (σ τ : Equiv.Perm I)
    (f : ∀ i, X i ≅ X (σ i)) (g : ∀ i, X i ≅ X (τ i)) :
    components p (σ.trans τ) (fun i => f i ≪≫ g (σ i)) =
      fun i => components p σ f i ≪≫ components p τ g (σ i) := by
  funext i
  apply Iso.ext
  simp [components, Category.assoc]

end Q473.Path2934
