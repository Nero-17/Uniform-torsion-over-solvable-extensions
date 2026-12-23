import Mathlib.CategoryTheory.Equivalence

namespace Q473.Realize2775
open CategoryTheory

universe uI uC uD vI vC vD

theorem realize_tower {I : Type uI} {C : Type uC} {D : Type uD}
    [Category.{vI} I] [Category.{vC} C] [Category.{vD} D]
    (F : C ≌ D) (X : I ⥤ D) :
    ∃ (Y : I ⥤ C) (e : Y ⋙ F.functor ≅ X),
      ∀ (i j : I) (f : i ⟶ j),
        F.functor.map (Y.map f) = e.hom.app i ≫ X.map f ≫ e.inv.app j ∧
        ∀ g : Y.obj i ⟶ Y.obj j,
          F.functor.map g = e.hom.app i ≫ X.map f ≫ e.inv.app j → g = Y.map f := by
  let Y := X ⋙ F.inverse
  let e : Y ⋙ F.functor ≅ X :=
    Functor.associator X F.inverse F.functor ≪≫
      Functor.isoWhiskerLeft X F.counitIso ≪≫ X.rightUnitor
  refine ⟨Y, e, ?_⟩
  intro i j f
  have h : F.functor.map (Y.map f) = e.hom.app i ≫ X.map f ≫ e.inv.app j := by
    change (Y ⋙ F.functor).map f = _
    rw [← Category.assoc, ← e.hom.naturality f, Category.assoc, e.hom_inv_id_app,
      Category.comp_id]
  exact ⟨h, fun g hg => F.functor.map_injective (hg.trans h.symm)⟩

end Q473.Realize2775
#print axioms Q473.Realize2775.realize_tower
