import Q473Plus.Effect.ScaledTuple
import Mathlib.Algebra.Category.ModuleCat.Presheaf.Monoidal
import Mathlib.CategoryTheory.Sites.PreservesLocallyBijective
namespace Q473Plus.Effect.Payload
open CategoryTheory AlgebraicGeometry MonoidalCategory
noncomputable section
variable {X : Scheme.{0}} (M N : X.Modules) (U : X.Opens)

abbrev rawTensor : PresheafOfModulesOfCommRing X.presheaf :=
  underlyingModule M ⊗ underlyingModule N

def tensorLine : X.Modules :=
  (PresheafOfModules.sheafification (𝟙 X.ringCatSheaf.obj)).obj (rawTensor M N)

abbrev overRing := (Over.forget U).op ⋙ X.presheaf

abbrev overModule : PresheafOfModulesOfCommRing (overRing U) :=
  (SheafOfModules.over M U).val

def tensorUnitMap : overModule M U ⊗ overModule N U ⟶ overModule (tensorLine M N) U where
  app V := ((PresheafOfModules.sheafificationAdjunction (𝟙 X.ringCatSheaf.obj)).unit.app
    (rawTensor M N)).app ((Over.forget U).op.obj V)
  naturality := by
    intro V W i
    exact ((PresheafOfModules.sheafificationAdjunction (𝟙 X.ringCatSheaf.obj)).unit.app
      (rawTensor M N)).naturality ((Over.forget U).op.map i)

def tensorLocalIso (f : SheafOfModules.over M U ≅ SheafOfModules.unit _)
    (g : SheafOfModules.over N U ≅ SheafOfModules.unit _) :
    overModule M U ⊗ overModule N U ≅ 𝟙_ (PresheafOfModulesOfCommRing (overRing U)) :=
  let a : overModule M U ≅ 𝟙_ (PresheafOfModulesOfCommRing (overRing U)) :=
    (SheafOfModules.forget _).mapIso f
  let b : overModule N U ≅ 𝟙_ (PresheafOfModulesOfCommRing (overRing U)) :=
    (SheafOfModules.forget _).mapIso g
  (a ⊗ᵢ b) ≪≫ λ_ _
end
end Q473Plus.Effect.Payload
