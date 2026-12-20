import Mathlib
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
namespace Q473Plus
variable {W U S Ω : Scheme.{0}} (f : W ⟶ U) (p : W ⟶ Ω)
  (t : U ⟶ S) (y : Ω ⟶ S) (h : IsPullback f p t y)

noncomputable def sectionPB :
    {z : Ω ⟶ W // z ≫ p = 𝟙 Ω} ≃ {z : Ω ⟶ U // z ≫ t = y} where
  toFun z := ⟨z.val ≫ f, by rw [Category.assoc,h.w,← Category.assoc,z.property,Category.id_comp]⟩
  invFun z := ⟨h.lift z.val (𝟙 Ω) (by rw [z.property,Category.id_comp]), by simp⟩
  left_inv z := by
    apply Subtype.ext
    apply h.hom_ext
    · exact h.lift_fst _ _ _
    · exact (h.lift_snd _ _ _).trans z.property.symm
  right_inv z := Subtype.ext (h.lift_fst _ _ _)

theorem sectionPB_apply (z : {z : Ω ⟶ W // z ≫ p = 𝟙 Ω}) :
    (sectionPB f p t y h z).val = z.val ≫ f := rfl
end Q473Plus
