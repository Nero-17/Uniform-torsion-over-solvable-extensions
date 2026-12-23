import Mathlib
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace
open AlgebraicGeometry.Scheme.Modules
namespace Q473.CE74.ChartQC2574
noncomputable section
universe u
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true

variable {X : Scheme.{u}} [IsLocallyNoetherian X] (G : X.Modules)

def finiteChart {A : CommRingCat.{u}} (F : (Spec A).Modules) : Prop :=
  ∃ M : ModuleCat.{u} A, Module.Finite A M ∧ Nonempty ((tilde.functor A).obj M ≅ F)

def coherent : Prop := ∀ (A : CommRingCat.{u}) [IsNoetherianRing A]
    (j : Spec A ⟶ X) [IsOpenImmersion j], finiteChart ((restrictFunctor j).obj G)

set_option maxHeartbeats 3200000 in
theorem presentation_on_open (h : coherent G) (U : X.Opens) (hu : IsAffineOpen U) :
    Nonempty (G.over U).Presentation := by
  let A := Γ(X,U)
  let j : Spec A ⟶ X := hu.isoSpec.inv ≫ U.ι
  haveI : IsOpenImmersion j := by unfold j; infer_instance
  haveI : IsNoetherianRing A := isLocallyNoetherian_Spec.mp
    (isLocallyNoetherian_of_isOpenImmersion j)
  obtain ⟨M,_,⟨e⟩⟩ := h A j
  let p : (tilde M).Presentation := presentationTilde.{u} M Set.univ (by simp) _ (Submodule.span_eq _)
  let q : (G.restrict j).Presentation := SheafOfModules.Presentation.ofIsIso e.hom p
  let d : restrictFunctor j ⋙ restrictFunctor hu.isoSpec.hom ≅ restrictFunctor U.ι :=
    (restrictFunctorComp _ _).symm ≪≫ restrictFunctorCongr (by simp [j])
  let b : (G.restrict U.ι).Presentation := SheafOfModules.Presentation.ofIsIso
    (d.app G).hom (presentationRestrict hu.isoSpec.hom q)
  let E := overEquiv U
  let α (N : X.Modules) : E.inverse.obj (N.restrict U.ι) ≅ N.over U :=
    E.inverse.mapIso ((overFunctorEquiv U).app N).symm ≪≫ E.unitIso.symm.app _
  let η : SheafOfModules.unit (X.ringCatSheaf.over U) ≅
      E.inverse.obj (SheafOfModules.unit U.toScheme.ringCatSheaf) :=
    (α (SheafOfModules.unit X.ringCatSheaf)).symm ≪≫ E.inverse.mapIso (restrictUnitIso U.ι)
  exact ⟨SheafOfModules.Presentation.ofIsIso (α G).hom (b.map E.inverse η)⟩

set_option maxHeartbeats 3200000 in
theorem chartqc (h : coherent G) : G.IsQuasicoherent := by
  obtain ⟨s,hs,heq⟩ := Opens.isBasis_iff_cover.mp X.isBasis_affineOpens (⊤ : X.Opens)
  let M : SheafOfModules.{u} X.ringCatSheaf := G
  let U : ↥s → X.Opens := fun i => i.val
  let q : SheafOfModules.QuasicoherentData.{u,u} (C := X.Opens)
      (R := X.ringCatSheaf) M :=
    { I := ↥s
      X := U
      coversTop := by
        rw [Opens.coversTop_iff, IsOpenCover]
        change (⨆ i : ↥s, i.val) = (⊤ : X.Opens)
        rw [← sSup_eq_iSup']
        exact heq.symm
      presentation := fun i => (presentation_on_open G h i.val (hs i.property)).some }
  exact q.isQuasicoherent

#print axioms chartqc
end
end Q473.CE74.ChartQC2574
