import Q473Plus.Effect.FrameRetraction
namespace Q473Plus.Effect.Payload
open CategoryTheory AlgebraicGeometry Opposite
noncomputable section
variable {X : Scheme.{0}} (M : X.Modules) (U : X.Opens)
  (f : SheafOfModules.over M U ≅ SheafOfModules.unit _)
  {F : Type} [Field F] (x : Spec (CommRingCat.of F) ⟶ X) (h : ⊤ ≤ x ⁻¹ᵁ U)

theorem frame_spanning (y : atPoint M x) :
    ∃ a : F, a • fibreValue M x (frameOfIso M U f) h = y := by
  obtain ⟨b,hb,one⟩ := frame_retraction M U f x h
  let r : Γ(Spec (CommRingCat.of F),⊤) := (chartPull M U f x h).app ⊤ y
  have e : b.app ⊤ r = y :=
    ConcreteCategory.congr_hom (congrArg (fun z => Scheme.Modules.Hom.app z ⊤) hb) y
  refine ⟨(Scheme.ΓSpecIso (.of F)).hom r, ?_⟩
  have q := Scheme.Modules.Hom.app_smul b r (1 : Γ(Spec (CommRingCat.of F),⊤))
  change b.app ⊤ (r * 1 : Γ(Spec (CommRingCat.of F),⊤)) = _ at q
  rw [mul_one,one,e] at q
  change ((Scheme.ΓSpecIso (.of F)).inv ≫
    (Spec (CommRingCat.of F)).presheaf.map (𝟙 ⊤).op)
    ((Scheme.ΓSpecIso (.of F)).hom r) • fibreValue M x (frameOfIso M U f) h = y
  simp
  exact q.symm

include f h in
theorem frame_rank : Module.finrank F (atPoint M x) = 1 := by
  apply finrank_eq_one_iff'.mpr
  exact ⟨_,frame_nonzero M U f x h,frame_spanning M U f x h⟩
end
end Q473Plus.Effect.Payload
