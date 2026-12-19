import Q473Plus.Effect.OverTensor
namespace Q473Plus.Effect.Payload
open CategoryTheory AlgebraicGeometry MonoidalCategory
noncomputable section
variable {X : Scheme.{0}} (M N : X.Modules) (U : X.Opens)
  (f : SheafOfModules.over M U ≅ SheafOfModules.unit _)
  (g : SheafOfModules.over N U ≅ SheafOfModules.unit _)

def tensorTrivMap : SheafOfModules.unit (X.ringCatSheaf.over U) ⟶
    SheafOfModules.over (tensorLine M N) U where
  val := (tensorLocalIso M N U f g).inv ≫ tensorUnitMap M N U

theorem over_unit_bijective (P : X.Opensᵒᵖ ⥤ Ab)
    (D : (Over U)ᵒᵖ ⥤ Ab) (a : (Over.forget U).op ⋙ P ≅ D) :
    let J := Opens.grothendieckTopology X
    let q := Functor.whiskerLeft (Over.forget U).op (CategoryTheory.toSheafify J P)
    Presheaf.IsLocallyInjective (J.over U) (a.inv ≫ q) ∧
      Presheaf.IsLocallySurjective (J.over U) (a.inv ≫ q) := by
  let J := Opens.grothendieckTopology X
  let q := Functor.whiskerLeft (Over.forget U).op (CategoryTheory.toSheafify J P)
  have : Presheaf.IsLocallyInjective (J.over U) q :=
    Presheaf.isLocallyInjective_whisker (J.over U) J (Over.forget U) (CategoryTheory.toSheafify J P)
  have : Presheaf.IsLocallySurjective (J.over U) q :=
    Presheaf.isLocallySurjective_whisker (J.over U) J (Over.forget U) (CategoryTheory.toSheafify J P)
  exact ⟨Presheaf.isLocallyInjective_comp (J.over U) a.inv q,
    Presheaf.isLocallySurjective_comp (J.over U) a.inv q⟩

set_option maxHeartbeats 500000 in
theorem tensorTriv_isIso : IsIso (tensorTrivMap M N U f g) := by
  let P := (rawTensor M N).presheaf
  let a := (PresheafOfModules.toPresheaf _).mapIso (tensorLocalIso M N U f g)
  let F := SheafOfModules.toSheaf.{0} (X.ringCatSheaf.over U)
  rw [← isIso_iff_of_reflects_iso _ F]
  apply (Sheaf.isLocallyBijective_iff_isIso _).mp
  exact over_unit_bijective U P _ a
end
end Q473Plus.Effect.Payload
