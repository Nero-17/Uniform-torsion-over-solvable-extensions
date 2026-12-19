import Q473Plus.Effect.EffectiveDescent
namespace Q473Plus.Effect.Payload
open CategoryTheory Category MonoidalCategory CartesianMonoidalCategory AddMonObj
universe u v
variable {C : Type u} [Category.{v} C] [CartesianMonoidalCategory C] [BraidedCategory C] {A D : C}
    [AddGrpObj A] [IsCommAddMonObj A] [AddGrpObj D]

theorem nsmul_hom (A : C) [AddGrpObj A] [IsCommAddMonObj A] (n : ℕ) :
    IsAddMonHom (n • (𝟙 A)) := by
  constructor
  · rw [AddMonObj.comp_nsmul,comp_id]
    have hz : (0 : 𝟙_ C ⟶ A) = ζ[A] := by simp [Hom.zero_def]
    rw [← hz,smul_zero]
  · have eq (X : C) (x y : X ⟶ A) :
        (x+y) ≫ (n • (𝟙 A)) = x ≫ (n • (𝟙 A)) + y ≫ (n • (𝟙 A)) := by
      simp only [AddMonObj.comp_nsmul,comp_id,smul_add]
    have h := eq (A ⊗ A) (fst A A) (snd A A)
    rw [Hom.add_def, lift_fst_snd, id_comp, Hom.add_def] at h
    refine h.trans ?_
    congr 1
    ext <;> simp

theorem multiplication_descent (n : ℕ)
    [EffectiveEpi (n • (𝟙 A))] [Epi ((n • (𝟙 A)) ⊗ₘ (n • (𝟙 A)))]
    (φ : A ⟶ D) [IsAddMonHom φ]
    (kill : ∀ {T : C} (x : T ⟶ A), n • x = 0 → x ≫ φ = 0) :
    (∀ {T : C} (x y : T ⟶ A), n • x = n • y → x ≫ φ = y ≫ φ) ∧
    ∃! ψ : A ⟶ D, (n • (𝟙 A)) ≫ ψ = φ ∧ IsAddMonHom ψ := by
  let _ := nsmul_hom A n
  have ker {T : C} (x : T ⟶ A) (hx : x ≫ (n • (𝟙 A)) = 0) : x ≫ φ = 0 :=
    kill x (by simpa only [AddMonObj.comp_nsmul,comp_id] using hx)
  refine ⟨?_,group_descent _ φ ker⟩
  intro T x y h
  exact group_overlap _ φ ker x y (by simpa only [AddMonObj.comp_nsmul,comp_id] using h)

end Q473Plus.Effect.Payload
