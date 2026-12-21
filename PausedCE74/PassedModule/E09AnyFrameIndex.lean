import D09AnyFrame

namespace Q473Plus.Cad.LevelThree
open TateFrame Q473.ITateProd Q473Plus.Cad.Fiber7
open Q473.Main Q473.ModelBridge Q473.DepthBridge Q473.PrimeBridge Q473.Variety
open Q473Plus.Effect.RankTables

theorem e09_any_frame_index {K : Type} [Field K] [NumberField K]
    (A : AbelianVariety K) (analytic : GeometricUniformisation) :
    letI := threeModule ↥(primary 3 A.Points)
    ∀ m : Marking A.dim ↥(threePoints ↥(primary 3 A.Points)),
      (metricLevelStabilizer A 3).index = Nat.card (levelThreeMarkedRepresentation (geometricThreeRep A) m).range ∧
      (metricLevelStabilizer A 3).index ≤ Nat.card (Change A.dim) := by
  classical
  letI := threeModule ↥(primary 3 A.Points)
  intro m
  let f := levelThreeMarkedRepresentation (geometricThreeRep A)
    m
  have eq : (metricLevelStabilizer A 3).index = Nat.card f.range := by
    rw [← d09_any_geometric_frame_kernel A analytic m]
    exact Nat.card_congr (QuotientGroup.quotientKerEquivRange f).toEquiv
  refine ⟨eq, ?_⟩
  rw [eq]
  letI : Finite (Change A.dim) := by
    refine Finite.of_injective (fun g : Change A.dim => fun x => g x) ?_
    intro g h he
    exact DFunLike.ext _ _ (fun x => congrFun he x)
  exact Nat.card_le_card_of_injective (fun x : f.range => x.val) Subtype.val_injective

#print axioms e09_any_frame_index
end Q473Plus.Cad.LevelThree

