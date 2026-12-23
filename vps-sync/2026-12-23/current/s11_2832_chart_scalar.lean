import Mathlib

open CategoryTheory AlgebraicGeometry
open AlgebraicGeometry.Scheme.Modules
namespace Q473.CE74.ChartScalar
noncomputable section
universe u
variable {X : Scheme.{u}} {K : Type u} [Field K] {ι : Type u}
  (π : X ⟶ Spec (CommRingCat.of K)) (M : X.Modules)

def scalars (V : X.Opens) : K →+* Γ(X,V) :=
  ((Scheme.ΓSpecIso (.of K)).inv ≫ π.appTop ≫ X.presheaf.map (homOfLE le_top).op).hom

abbrev actions (V : X.Opens) : Module K Γ(M,V) :=
  Module.compHom _ (scalars π V)
variable {U : X.Opens} (hU : IsAffineOpen U) (D : X.Modules)

/-- Identify sections on the actual open with sections on its canonical spectrum. -/
def chartSections : Γ(D, U) ≃+ Γ(D.restrict hU.fromSpec, ⊤) := by
  let i : Γ(D.restrict hU.fromSpec, ⊤) ≅ Γ(D, U) :=
    D.restrictAppIso hU.fromSpec ⊤ ≪≫
      D.presheaf.mapIso (eqToIso (hU.fromSpec.image_top_eq_opensRange.trans
        hU.opensRange_fromSpec).symm).op
  exact {
    toFun := fun x => i.inv x
    invFun := fun y => i.hom y
    left_inv := fun x => ConcreteCategory.congr_hom i.inv_hom_id x
    right_inv := fun y => ConcreteCategory.congr_hom i.hom_inv_id y
    map_add' := fun x y => map_add i.inv.hom x y }

set_option backward.isDefEq.respectTransparency false in
theorem chartRing :
    X.presheaf.map (eqToHom (hU.fromSpec.image_top_eq_opensRange.trans
      hU.opensRange_fromSpec)).op ≫ (hU.fromSpec.appIso ⊤).hom =
      (Scheme.ΓSpecIso Γ(X,U)).inv ≫
        (Spec Γ(X,U)).presheaf.map (⊤ : (Spec Γ(X,U)).Opens).leTop.op := by
  rw [Scheme.Hom.appIso_hom', Scheme.Hom.map_appLE, Scheme.Hom.appLE,
    hU.fromSpec_app_self, Category.assoc, ← Functor.map_comp]
  rfl

set_option backward.isDefEq.respectTransparency false in
theorem chart_smul (r : Γ(X,U)) (x : Γ(D,U)) :
    chartSections hU D (r • x) = r • chartSections hU D x := by
  let j := eqToHom (hU.fromSpec.image_top_eq_opensRange.trans hU.opensRange_fromSpec)
  change (D.restrictAppIso hU.fromSpec ⊤).inv (D.presheaf.map j.op (r • x)) =
    r • (D.restrictAppIso hU.fromSpec ⊤).inv (D.presheaf.map j.op x)
  rw [D.map_smul, Scheme.Modules.smul_restrictAppIso_inv_apply,
    Scheme.Modules.smul_Spec_def]
  have hr := ConcreteCategory.congr_hom (chartRing hU) r
  rw [ConcreteCategory.comp_apply, ConcreteCategory.comp_apply] at hr
  exact congrArg (fun a : Γ(Spec Γ(X,U), ⊤) =>
    a • (D.restrictAppIso hU.fromSpec ⊤).inv (D.presheaf.map j.op x)) hr

theorem chart_scalar (c : K) (x : Γ(D,U)) :
    letI : Module K Γ(D,U) := actions π D U
    letI : Module K Γ(D.restrict hU.fromSpec, ⊤) := Module.compHom _ (scalars π U)
    chartSections hU D (c • x) = c • chartSections hU D x := by
  exact chart_smul hU D (scalars π U c) x

end
end Q473.CE74.ChartScalar
