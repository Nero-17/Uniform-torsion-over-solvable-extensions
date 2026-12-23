import Mathlib

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace Opposite
open AlgebraicGeometry.Scheme.Modules
namespace Q473.CE74.GenericStalk2574
noncomputable section
universe u
set_option maxHeartbeats 2400000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable (X : Scheme.{u}) [IsIntegral X]

abbrev underlying := toPresheaf X ⋙
  TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} (genericPoint X)

local instance scalar (M : X.Modules) :
    Module X.functionField ↑((underlying X).obj M) :=
  inferInstanceAs (Module (X.presheaf.stalk (genericPoint X))
    ↑(TopCat.Presheaf.stalk
      (PresheafOfModules.presheaf (R := X.presheaf ⋙ forget₂ CommRingCat RingCat) M.val)
      (genericPoint X)))

theorem germ_linear {M N : X.Modules} (f : M ⟶ N)
    (r : X.functionField) (z : (underlying X).obj M) :
    (underlying X).map f (r • z) = r • (underlying X).map f z := by
  let x := genericPoint X
  obtain ⟨V,hV,s,rfl⟩ := TopCat.Presheaf.exists_germ_eq X.presheaf (x := x) r
  obtain ⟨U,hUV,hU,m,rfl⟩ :=
    TopCat.Presheaf.exists_le_germ_eq M.presheaf (x := x) z hV
  have hs := X.presheaf.germ_res_apply (homOfLE hUV) x hU s
  rw [← hs]
  let a := X.presheaf.map (homOfLE hUV).op s
  have hmap (t : M.val.obj (op U)) :=
    TopCat.Presheaf.stalkFunctor_map_germ_apply U x hU f.mapPresheaf t
  have left := PresheafOfModules.germ_smul (R := X.presheaf) M.val x U hU a m
  have right := PresheafOfModules.germ_smul (R := X.presheaf) N.val x U hU a
    (f.val.app (op U) m)
  let act : (underlying X).obj N → (underlying X).obj N :=
    fun w => (X.presheaf.germ U x hU a : X.functionField) • w
  exact (congrArg (fun w : (underlying X).obj M => (underlying X).map f w)
    left.symm).trans ((hmap (a • m)).trans
      ((congrArg (N.presheaf.germ U x hU)
        (f.app_smul a m)).trans
        (right.trans (congrArg act (hmap m).symm))))

def fiber : X.Modules ⥤ ModuleCat.{u} X.functionField where
  obj M := ModuleCat.of X.functionField ((underlying X).obj M)
  map f := ModuleCat.ofHom
    { toFun := (underlying X).map f
      map_add' := map_add _
      map_smul' := germ_linear X f }
  map_id M := by
    ext z
    exact ConcreteCategory.congr_hom (show (underlying X).map (𝟙 M) = 𝟙 _ from
      (underlying X).map_id M) z
  map_comp f g := by
    ext z
    exact ConcreteCategory.congr_hom ((underlying X).map_comp f g) z

abbrev abStalk := TopCat.Sheaf.forget AddCommGrpCat.{u} X ⋙
  TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} (genericPoint X)

instance underlying_limits : PreservesFiniteLimits (underlying X) :=
  comp_preservesFiniteLimits (SheafOfModules.toSheaf.{u} X.ringCatSheaf) (abStalk X)

theorem forget_colimits : PreservesFiniteColimits
    (SheafOfModules.toSheaf.{u} X.ringCatSheaf) := by
  let R := X.ringCatSheaf
  let L := PresheafOfModules.sheafification.{u} (R := R) (𝟙 R.obj)
  let U := SheafOfModules.toSheaf.{u} R
  let A := PresheafOfModules.sheafificationAdjunction.{u} (R := R) (𝟙 R.obj)
  haveI : PreservesFiniteColimits (L ⋙ U) :=
    comp_preservesFiniteColimits (PresheafOfModules.toPresheaf.{u} R.obj)
      (presheafToSheaf _ AddCommGrpCat.{u})
  change PreservesFiniteColimits U
  constructor
  intro J _ _
  constructor
  intro F
  let P := F ⋙ SheafOfModules.forget R
  let e : F ≅ P ⋙ L :=
    Functor.isoWhiskerLeft F (asIso A.counit).symm
  haveI : PreservesColimit (P ⋙ L) U := by
    apply preservesColimit_of_preserves_colimit_cocone
      (isColimitOfPreserves L (colimit.isColimit P))
    exact isColimitOfPreserves (L ⋙ U) (colimit.isColimit P)
  exact preservesColimit_of_iso_diagram U e.symm

instance underlying_colimits : PreservesFiniteColimits (underlying X) := by
  letI := forget_colimits X
  exact comp_preservesFiniteColimits (SheafOfModules.toSheaf.{u} X.ringCatSheaf) (abStalk X)

instance fiber_limits : PreservesFiniteLimits (fiber X) := by
  let U := forget₂ (ModuleCat.{u} X.functionField) AddCommGrpCat.{u}
  haveI : PreservesFiniteLimits (fiber X ⋙ U) := underlying_limits X
  exact preservesFiniteLimits_of_reflects_of_preserves (fiber X) U

instance fiber_colimits : PreservesFiniteColimits (fiber X) := by
  let U := forget₂ (ModuleCat.{u} X.functionField) AddCommGrpCat.{u}
  haveI : PreservesFiniteColimits (fiber X ⋙ U) := underlying_colimits X
  exact preservesFiniteColimits_of_reflects_of_preserves (fiber X) U

variable {M N : X.Modules} (f : M ⟶ N)

def kernelIso : (fiber X).obj (kernel f) ≅ kernel ((fiber X).map f) :=
  PreservesKernel.iso (fiber X) f

def cokernelIso : (fiber X).obj (cokernel f) ≅ cokernel ((fiber X).map f) :=
  PreservesCokernel.iso (fiber X) f

theorem kernel_compat :
    (kernelIso X f).inv ≫ (fiber X).map (kernel.ι f) = kernel.ι ((fiber X).map f) :=
  PreservesKernel.iso_inv_ι (fiber X) f

theorem cokernel_compat :
    (fiber X).map (cokernel.π f) ≫ (cokernelIso X f).hom = cokernel.π ((fiber X).map f) :=
  PreservesCokernel.π_iso_hom (fiber X) f

end
end Q473.CE74.GenericStalk2574