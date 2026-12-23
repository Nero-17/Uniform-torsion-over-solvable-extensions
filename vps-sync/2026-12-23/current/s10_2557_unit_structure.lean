import s10_2557_tensor_pullback
import Mathlib.AlgebraicGeometry.Modules.Sheaf
import Mathlib.Algebra.Category.ModuleCat.Sheaf.PullbackFree

open CategoryTheory AlgebraicGeometry Opposite
open AlgebraicGeometry.Scheme.Modules

namespace Q473Plus.Volume.UnitStructure
noncomputable section
universe u
variable {B X : Scheme.{u}} (i : B ⟶ X)
set_option backward.isDefEq.respectTransparency.types false

abbrev structureModule (Y : Scheme.{u}) : Y.Modules :=
  SheafOfModules.unit Y.ringCatSheaf

def comparison :
    (pullback i).obj (structureModule X) ≅ structureModule B :=
  Q473.CE74.PullbackFrames.unitIso i

def transported : structureModule X ⟶ (pushforward i).obj (structureModule B) :=
  (pullbackPushforwardAdjunction i).unit.app (structureModule X) ≫
    (pushforward i).map (comparison i).hom

theorem transported_eq :
    transported i = SheafOfModules.unitToPushforwardObjUnit i.toRingCatSheafHom := by
  unfold transported
  rw [← Adjunction.homEquiv_apply]
  exact SheafOfModules.pullbackPushforwardAdjunction_homEquiv_pullbackObjUnitToUnit
    i.toRingCatSheafHom

theorem sections (U : X.Opens) (a : X.presheaf.obj (op U)) :
    (transported i).app U a = i.app U a := by
  rw [transported_eq]
  rfl

theorem additive_stalk (x : X) :
    (TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).map
      ((pullbackPushforwardAdjunction i).unit.app (structureModule X)).mapPresheaf ≫
    (TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).map
      ((pushforward i).map (comparison i).hom).mapPresheaf =
    (TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).map
      ((toPresheaf X).map
        (SheafOfModules.unitToPushforwardObjUnit i.toRingCatSheafHom)) := by
  let S := toPresheaf X ⋙ TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x
  have h := congrArg S.map (transported_eq i)
  unfold transported at h
  rw [Functor.map_comp] at h
  exact h

end
end Q473Plus.Volume.UnitStructure
