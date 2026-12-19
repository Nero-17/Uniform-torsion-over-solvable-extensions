import Mathlib
namespace Q473Plus.Effect.Payload
open CategoryTheory Category
universe u v
variable {C : Type u} [Category.{v} C] {A B D : C}

theorem preadditive_descent [Preadditive C] (p : A ⟶ B) [EffectiveEpi p] (φ : A ⟶ D)
    (kill : ∀ {T : C} (x : T ⟶ A), x ≫ p = 0 → x ≫ φ = 0) :
    (∀ {T : C} (x y : T ⟶ A), x ≫ p = y ≫ p → x ≫ φ = y ≫ φ) ∧
    ∃! ψ : B ⟶ D, p ≫ ψ = φ ∧ ∀ {T : C} (x y : T ⟶ B), (x+y) ≫ ψ = x ≫ ψ + y ≫ ψ := by
  have compat {T : C} (x y : T ⟶ A) (h : x ≫ p = y ≫ p) : x ≫ φ = y ≫ φ := by
    have hz := kill (x-y) (by rw [Preadditive.sub_comp,h,sub_self])
    rwa [Preadditive.sub_comp,sub_eq_zero] at hz
  exact ⟨compat,EffectiveEpi.desc p φ compat,⟨EffectiveEpi.fac p φ compat,
    by intros; rw [Preadditive.add_comp]⟩,fun ψ h => EffectiveEpi.uniq p φ compat ψ h.1⟩

section
open MonoidalCategory CartesianMonoidalCategory AddMonObj
variable [CartesianMonoidalCategory C] [AddGrpObj A] [AddGrpObj B] [AddGrpObj D]

theorem group_overlap (p : A ⟶ B) [IsAddMonHom p] (φ : A ⟶ D) [IsAddMonHom φ]
    (kill : ∀ {T : C} (x : T ⟶ A), x ≫ p = 0 → x ≫ φ = 0)
    {T : C} (x y : T ⟶ A) (h : x ≫ p = y ≫ p) : x ≫ φ = y ≫ φ := by
  have hz := kill (x-y) (by rw [AddGrpObj.sub_comp,h,sub_self])
  rwa [AddGrpObj.sub_comp,sub_eq_zero] at hz

theorem group_descent (p : A ⟶ B) [IsAddMonHom p] [EffectiveEpi p] [Epi (p ⊗ₘ p)]
    (φ : A ⟶ D) [IsAddMonHom φ]
    (kill : ∀ {T : C} (x : T ⟶ A), x ≫ p = 0 → x ≫ φ = 0) :
    ∃! ψ : B ⟶ D, p ≫ ψ = φ ∧ IsAddMonHom ψ := by
  let ψ := EffectiveEpi.desc p φ (group_overlap p φ kill)
  have fac : p ≫ ψ = φ := EffectiveEpi.fac p φ _
  refine ⟨ψ,⟨fac,⟨?_,?_⟩⟩,fun g h => EffectiveEpi.uniq p φ _ g h.1⟩
  · rw [← IsAddMonHom.zero_hom p,assoc,fac,IsAddMonHom.zero_hom]
  · apply (cancel_epi (p ⊗ₘ p)).mp
    rw [← assoc,← IsAddMonHom.add_hom p,assoc,fac,IsAddMonHom.add_hom φ,
      ← assoc,tensorHom_comp_tensorHom,fac]
end
end Q473Plus.Effect.Payload
