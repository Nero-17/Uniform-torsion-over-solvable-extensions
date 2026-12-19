import Q473.DepthBridge.ChangeEnds
import Q473.DepthBridge.GroundRepresented

/-! Lifting a represented homomorphism to a chosen base change. -/

noncomputable section
open CategoryTheory AlgebraicGeometry Q473.Variety Q473.DepthBridge
namespace Q473.Division

/-- The point map lifts through the section equivalence of the pullback.
Postcomposing with this equivalence preserves surjectivity and the kernel. -/
theorem cm_pullback {F L : Type} [Field F] [Field L] [IsAlgClosed L]
    {B : AbelianVariety L} {Y : AbelianVariety F} {s : Spec (.of L) ⟶ Spec (.of F)}
    (P : PullbackModel Y s)
    (i : B.sections (CMBasePoint L) →+ Y.sections (Over.mk s))
    (hi : RepresentedHom B Y s i) (hs : Function.Surjective i) (hk : Finite i.ker) :
    ∃ f : GroundMap B P.variety, Function.Surjective (f.app (CMBasePoint L)) ∧
      Finite (f.app (CMBasePoint L)).ker := by
  let base : Over.mk s ≅ (Over.map s).obj (CMBasePoint L) :=
    Over.isoMk (Iso.refl _) (by
      change 𝟙 (Spec (.of L)) ≫ 𝟙 (Spec (.of L)) ≫ s = s
      rw [Category.id_comp, Category.id_comp])
  let e := (P.eval (CMBasePoint L)).trans (PullbackModel.alongIso Y base)
  let a := e.symm.toAddMonoidHom.comp i
  obtain ⟨u, hu, hpoint⟩ := hi
  let U : Y.sections ((Over.map s).obj B.obj) := Over.homMk u hu
  let lift : B.obj ⟶ P.variety.obj := (P.eval B.obj).symm U
  have hax (x : B.sections (CMBasePoint L)) :
      a x = (show CMBasePoint L ⟶ B.obj from x) ≫ lift := by
    apply e.injective
    change e (e.symm (i x)) = Y.restrict base.hom
      (P.eval _ (P.variety.restrict (show CMBasePoint L ⟶ B.obj from x)
        ((P.eval B.obj).symm U)))
    erw [AddEquiv.apply_symm_apply, P.natural, AddEquiv.apply_symm_apply]
    change (show Over.mk s ⟶ Y.obj from i x) = (show Over.mk s ⟶ Y.obj from _)
    ext1
    exact (hpoint x).trans (Category.id_comp _).symm
  have ha : RepresentedHom B P.variety (𝟙 _) a := by
    refine ⟨lift.left, lift.w.trans (Category.comp_id _).symm, ?_⟩
    intro x
    exact congrArg (fun y : CMBasePoint L ⟶ P.variety.obj => y.left) (hax x)
  obtain ⟨f, hf⟩ := exists_groundMap a ha
  have hker : a.ker = i.ker :=
    AddMonoidHom.ker_comp_of_injective i e.symm.toAddMonoidHom e.symm.injective
  refine ⟨f, ?_⟩
  rw [hf, hker]
  exact ⟨e.symm.surjective.comp hs, hk⟩

end Q473.Division
