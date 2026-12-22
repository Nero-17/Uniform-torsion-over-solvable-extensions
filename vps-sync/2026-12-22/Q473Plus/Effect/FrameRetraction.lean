import Q473Plus.Effect.PushExt
namespace Q473Plus.Effect.Payload
open CategoryTheory AlgebraicGeometry Opposite
noncomputable section
variable {X Y : Scheme.{0}} (N : Y.Modules)

theorem section_hom (s : Γ(N,⊤)) :
    ∃ a : structureModule Y ⟶ N, ∀ V : Y.Opens,
      a.app V (1 : Γ(Y,V)) = N.presheaf.map (homOfLE le_top).op s := by
  let t : N.val.sections := PresheafOfModules.sectionsMk
    (fun V => N.presheaf.map (homOfLE (le_top : V.unop ≤ ⊤)).op s) (by
      intro V W g
      change N.presheaf.map g (N.presheaf.map _ s) = _
      rw [← ConcreteCategory.comp_apply,← Functor.map_comp]
      rfl)
  refine ⟨(SheafOfModules.unitHomEquiv N).symm t,fun V => ?_⟩
  exact congrArg (fun z => z.val (op V)) ((SheafOfModules.unitHomEquiv N).apply_symm_apply t)

variable (M : X.Modules) (U : X.Opens)
  (f : SheafOfModules.over M U ≅ SheafOfModules.unit _)
  {F : Type} [Field F] (x : Spec (CommRingCat.of F) ⟶ X) (h : ⊤ ≤ x ⁻¹ᵁ U)

theorem frame_retraction :
    ∃ a : structureModule (Spec (CommRingCat.of F)) ⟶ (Scheme.Modules.pullback x).obj M,
      chartPull M U f x h ≫ a = 𝟙 _ ∧
      a.app ⊤ (1 : Γ(Spec (CommRingCat.of F),⊤)) = fibreValue M x (frameOfIso M U f) h := by
  let B := (Scheme.Modules.pullback x).obj M
  let w := frameOfIso M U f
  obtain ⟨a,ha⟩ := section_hom B (fibreValue M x w h)
  refine ⟨a,?_,?_⟩
  · apply ((Scheme.Modules.pullbackPushforwardAdjunction x).homEquiv M B).injective
    apply push_ext M U f x h
    change a.app (x ⁻¹ᵁ U) ((chartPull M U f x h).app (x ⁻¹ᵁ U) (pullSection M x w)) =
      pullSection M x w
    have q : (chartPull M U f x h).app (x ⁻¹ᵁ U) (pullSection M x w) =
        (1 : Γ(Spec (CommRingCat.of F),x ⁻¹ᵁ U)) :=
      (chartPull_app M U f x h U _).trans (evalChart_frame M U f x h)
    rw [q,ha]
    unfold fibreValue
    change B.presheaf.map _ (B.presheaf.map _ _) = _
    rw [← ConcreteCategory.comp_apply,← Functor.map_comp]
    exact ConcreteCategory.congr_hom (B.presheaf.map_id _) _
  · rw [ha]
    exact ConcreteCategory.congr_hom (B.presheaf.map_id _) _
end
end Q473Plus.Effect.Payload
