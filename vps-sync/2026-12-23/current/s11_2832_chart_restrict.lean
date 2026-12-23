import Mathlib

open CategoryTheory AlgebraicGeometry
namespace Q473.CE74.ChartRestrict2832
noncomputable section
universe u
set_option maxHeartbeats 3200000
set_option synthInstance.maxSize 6000
set_option backward.isDefEq.respectTransparency false

variable {X Y : Scheme.{u}} (p : Y ⟶ X) (U : X.Opens)
  (hU : IsAffineOpen U) (hW : IsAffineOpen (p ⁻¹ᵁ U))

theorem chart_square :
    Spec.map (p.app U) ≫ hU.fromSpec = hW.fromSpec ≫ p := by
  rw [Scheme.Hom.app_eq_appLE]
  exact IsAffineOpen.SpecMap_appLE_fromSpec p hU hW le_rfl

def chartIso :
    Scheme.Modules.pullback p ⋙ Scheme.Modules.restrictFunctor hW.fromSpec ≅
      Scheme.Modules.restrictFunctor hU.fromSpec ⋙
        Scheme.Modules.pullback (Spec.map (p.app U)) :=
  Functor.isoWhiskerLeft (Scheme.Modules.pullback p)
      (Scheme.Modules.restrictFunctorIsoPullback hW.fromSpec) ≪≫
    Scheme.Modules.pullbackComp hW.fromSpec p ≪≫
    Scheme.Modules.pullbackCongr (chart_square p U hU hW).symm ≪≫
    (Scheme.Modules.pullbackComp (Spec.map (p.app U)) hU.fromSpec).symm ≪≫
    Functor.isoWhiskerRight (Scheme.Modules.restrictFunctorIsoPullback hU.fromSpec).symm
      (Scheme.Modules.pullback (Spec.map (p.app U)))

def chartRestrict (D : X.Modules) :
    ((Scheme.Modules.pullback p).obj D).restrict hW.fromSpec ≅
      (Scheme.Modules.pullback (Spec.map (p.app U))).obj (D.restrict hU.fromSpec) :=
  (chartIso p U hU hW).app D

end
end Q473.CE74.ChartRestrict2832
#print axioms Q473.CE74.ChartRestrict2832.chartRestrict
