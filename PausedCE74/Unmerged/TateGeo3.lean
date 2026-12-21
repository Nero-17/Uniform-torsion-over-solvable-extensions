import IRigidGeometricQuot
import Q473TateTowerReduction
import Q473Tate2

namespace Q473Plus.Cad.Fiber7
open Q473.Main Q473.ModelBridge Q473.DepthBridge Q473.PrimeBridge Q473.Variety
open Q473.ITateProd Q473Plus.Cad.LevelThree Q473Plus.Effect.RankTables

def threeDivisionEquiv (M : Type) [AddCommGroup M] :
    ↥(threePoints M) ≃+ ↥(division M 3) where
  toFun x := ⟨x.val, x.property⟩
  invFun x := ⟨x.val, x.property⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl

def threePrimaryDivisionEquiv (M : Type) [AddCommGroup M] :
    ↥(threePoints ↥(primary 3 M)) ≃+ ↥(division M 3) :=
  (threeDivisionEquiv ↥(primary 3 M)).trans (primaryDivisionEquiv 3 1 M)

theorem threePrimaryDivisionEquiv_apply (M : Type) [AddCommGroup M]
    (x : threePoints ↥(primary 3 M)) :
    (threePrimaryDivisionEquiv M x).val = x.val.val := rfl

noncomputable def threeStandardEquiv {K : Type} [Field K] [NumberField K]
    (A : AbelianVariety K) (h : GeometricUniformisation) :
    ↥(threePoints ↥(primary 3 A.Points)) ≃+ Standard A.dim := by
  apply Classical.choice
  obtain ⟨ι, u, _⟩ := ((analytic_from_geometric_uniformisation h).1 K).1 A
  exact ⟨(threePrimaryDivisionEquiv A.Points).trans
    (A.divisionEquiv ι u 3 (by decide))⟩

end Q473Plus.Cad.Fiber7
