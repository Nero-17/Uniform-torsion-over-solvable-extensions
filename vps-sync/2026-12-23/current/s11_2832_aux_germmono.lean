import Q473Plus.Effect.NormalizedFrames
import Q473Plus.Effect.GenericCancel
import Q473Plus.Effect.SectionField

namespace Q473.GermMono2832
open CategoryTheory AlgebraicGeometry Q473Plus.Effect.Payload

variable {X : Scheme.{0}} [IsIntegral X] (M : X.Modules)

private theorem coefficient (V U W : X.Opens) (i : W ≤ V) (j : W ≤ U)
    (f : SheafOfModules.over M U ≅ SheafOfModules.unit _)
    (p : genericPoint X ∈ W) (s : Γ(M,V)) (a : Γ(X,W))
    (ha : a • M.presheaf.map (homOfLE j).op (frameOfIso M U f) =
      M.presheaf.map (homOfLE i).op s) :
    (X.presheaf.germ W _ p a : X.functionField) •
      M.presheaf.germ U _ (j p) (frameOfIso M U f) =
      M.presheaf.germ V _ (i p) s := by
  have hi := ConcreteCategory.congr_hom
    (M.presheaf.germ_res (homOfLE i) _ p) s
  have hj := ConcreteCategory.congr_hom
    (M.presheaf.germ_res (homOfLE j) _ p) (frameOfIso M U f)
  rw [ConcreteCategory.comp_apply, ← ha] at hi
  rw [ConcreteCategory.comp_apply] at hj
  rw [← hj]
  exact ((underlyingModule M).germ_smul _ W p a
    (M.presheaf.map (homOfLE j).op (frameOfIso M U f))).symm.trans hi

/-- The open-set form supplies the entire hz argument of big_image_of_cover. -/
theorem germ_injective (line : isLineModule M) (V : X.Opens)
    (hv : genericPoint X ∈ V) :
    Function.Injective (M.presheaf.germ V (genericPoint X) hv) := by
  intro s t eq
  choose U hu e using line
  let W : V → X.Opens := fun x => V ⊓ U x.val
  have cov : V ≤ iSup W := fun x hx =>
    TopologicalSpace.Opens.mem_iSup.mpr ⟨⟨x,hx⟩,hx,hu x⟩
  apply TopCat.Sheaf.eq_of_locally_eq' ⟨_,M.isSheaf⟩ W V
    (fun _ => homOfLE inf_le_left) cov
  intro x
  let i : W x ≤ V := inf_le_left
  let j : W x ≤ U x.val := inf_le_right
  let f := (e x.val).some
  have hne : Nonempty (W x) := ⟨⟨x.val,x.property,hu x.val⟩⟩
  have p : genericPoint X ∈ W x :=
    ((genericPoint_spec X).mem_open_set_iff (W x).isOpen).mpr (by simpa using hne)
  obtain ⟨a,ha⟩ := iso_local_frame M _ f _ j (M.presheaf.map (homOfLE i).op s)
  obtain ⟨b,hb⟩ := iso_local_frame M _ f _ j (M.presheaf.map (homOfLE i).op t)
  have he : a = b := by
    apply X.germToFunctionField_injective (W x)
    apply generic_cancel M (U x.val) f (j p)
    exact (coefficient M V _ _ i j f p s a ha).trans
      (eq.trans (coefficient M V _ _ i j f p t b hb).symm)
  subst b
  exact ha.symm.trans hb

theorem genericValue_injective (line : isLineModule M) :
    Function.Injective (genericValue M) :=
  germ_injective M line ⊤ trivial

end Q473.GermMono2832
#print axioms Q473.GermMono2832.genericValue_injective
