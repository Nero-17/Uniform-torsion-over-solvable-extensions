import Mathlib

open CategoryTheory AlgebraicGeometry
open AlgebraicGeometry.Scheme.Modules

namespace Q473.CE74.ChartUnit
noncomputable section
universe u
set_option maxHeartbeats 4000000
set_option synthInstance.maxSize 6000
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

variable {X Y : Scheme.{u}} (p : Y ⟶ X) (D : X.Modules)
    {U : X.Opens} (hU : IsAffineOpen U) (hY : IsAffineOpen (p ⁻¹ᵁ U))

abbrev chartMap (p : Y ⟶ X) (U : X.Opens) :=
  Spec.map (p.appLE U (p ⁻¹ᵁ U) le_rfl)

def rightComparison :
    pushforward (chartMap p U) ⋙ pushforward hU.fromSpec ≅
      pushforward hY.fromSpec ⋙ pushforward p :=
  pushforwardComp _ _ ≪≫
    pushforwardCongr (IsAffineOpen.SpecMap_appLE_fromSpec p hU hY le_rfl) ≪≫
    (pushforwardComp _ _).symm

def chartAdj :
    restrictFunctor hU.fromSpec ⋙ pullback (chartMap p U) ⊣
      pushforward hY.fromSpec ⋙ pushforward p :=
  ((restrictAdjunction hU.fromSpec).comp
    (pullbackPushforwardAdjunction (chartMap p U))).ofNatIsoRight
      (rightComparison p hU hY)

def actualAdj :
    pullback p ⋙ restrictFunctor hY.fromSpec ⊣ pushforward hY.fromSpec ⋙ pushforward p :=
  (pullbackPushforwardAdjunction p).comp (restrictAdjunction hY.fromSpec)

def comparison :
    restrictFunctor hU.fromSpec ⋙ pullback (chartMap p U) ≅
      pullback p ⋙ restrictFunctor hY.fromSpec :=
  (chartAdj p hU hY).leftAdjointUniq (actualAdj p hY)

/-- Compare on every open W, including U and any refinement in an overlap. -/
theorem chart_unit (W : X.Opens) (x : Γ(D,W)) :
    ((comparison p hU hY).hom.app D).app (hY.fromSpec ⁻¹ᵁ (p ⁻¹ᵁ W))
      (((rightComparison p hU hY).hom.app
        ((pullback (chartMap p U)).obj (D.restrict hU.fromSpec))).app W
          (((pullbackPushforwardAdjunction (chartMap p U)).unit.app
            (D.restrict hU.fromSpec)).app (hU.fromSpec ⁻¹ᵁ W)
              (((restrictAdjunction hU.fromSpec).unit.app D).app W x))) =
    ((restrictAdjunction hY.fromSpec).unit.app ((pullback p).obj D)).app (p ⁻¹ᵁ W)
      (((pullbackPushforwardAdjunction p).unit.app D).app W x) := by
  have h := Adjunction.unit_leftAdjointUniq_hom_app
    (chartAdj p hU hY) (actualAdj p hY) D
  exact ConcreteCategory.congr_hom (congrArg (fun f => Scheme.Modules.Hom.app f W) h) x

def sectionUnit (W : X.Opens) (x : Γ(D,W)) : Γ((pullback p).obj D, p ⁻¹ᵁ W) :=
  ((pullbackPushforwardAdjunction p).unit.app D).app W x

theorem restrict_unit {W T : X.Opens} (i : T ⟶ W) (x : Γ(D,W)) :
    ((pullback p).obj D).presheaf.map ((TopologicalSpace.Opens.map p.base).map i).op
      (sectionUnit p D W x) = sectionUnit p D T (D.presheaf.map i.op x) :=
  (ConcreteCategory.congr_hom
    (((pullbackPushforwardAdjunction p).unit.app D).mapPresheaf.naturality i.op) x).symm

theorem overlap (U V : X.Opens) (x : Γ(D,⊤)) :
    ((pullback p).obj D).presheaf.map
      ((TopologicalSpace.Opens.map p.base).map
        (homOfLE (inf_le_left : U ⊓ V ≤ U))).op
      (sectionUnit p D U (D.presheaf.map U.leTop.op x)) =
    ((pullback p).obj D).presheaf.map
      ((TopologicalSpace.Opens.map p.base).map
        (homOfLE (inf_le_right : U ⊓ V ≤ V))).op
      (sectionUnit p D V (D.presheaf.map V.leTop.op x)) := by
  rw [restrict_unit, restrict_unit]
  simp only [← ConcreteCategory.comp_apply, ← D.presheaf.map_comp]
  rfl

end
end Q473.CE74.ChartUnit
