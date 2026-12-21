import TateGeo11
import TateGeo12

namespace Q473Plus.Cad.LevelThree
open TateFrame Q473.ITateProd Q473Plus.Cad.Fiber7
open Q473.Main Q473.ModelBridge Q473.DepthBridge Q473.PrimeBridge Q473.Variety
open Q473Plus.Effect.RankTables

variable {K : Type} [Field K] [NumberField K]
  (A : AbelianVariety K) (analytic : GeometricUniformisation)

theorem actualThreeMarkedKernel :
    letI := threeModule ↥(primary 3 A.Points)
    (levelThreeMarkedRepresentation (geometricThreeRep A)
      (actualThreeMarking A analytic)).ker = metricLevelStabilizer A 3 := by
  letI := threeModule ↥(primary 3 A.Points)
  let m := actualThreeMarking A analytic
  ext σ
  rw [metric_marking_fixed A 3 (geo12Frame A analytic) σ]
  change levelThreeMarkedRepresentation (geometricThreeRep A) m σ = 1 ↔
    ∀ w : Standard A.dim, σ • (m w).val.val = (m w).val.val
  constructor
  · intro h w
    have hw := DFunLike.congr_fun h w
    change m.symm (geometricThreeRep A σ (m w)) = w at hw
    have hfix : geometricThreeRep A σ (m w) = m w :=
      m.symm.injective (hw.trans (m.symm_apply_apply w).symm)
    exact congrArg (fun x : ↥(threePoints ↥(primary 3 A.Points)) => x.val.val) hfix
  · intro h
    apply LinearEquiv.ext
    intro w
    change m.symm (geometricThreeRep A σ (m w)) = w
    have hfix : geometricThreeRep A σ (m w) = m w :=
      Subtype.ext (Subtype.ext (h w))
    rw [hfix, m.symm_apply_apply]

include analytic in
theorem actualThreeInverseStabilizer :
    ∃ a : Field.absoluteGaloisGroup K → Change A.dim,
      a 1 = 1 ∧ (∀ σ τ, a (σ * τ) = a τ * a σ) ∧
      ∀ σ, (a σ)⁻¹ = 1 ↔ σ ∈ metricLevelStabilizer A 3 := by
  letI := threeModule ↥(primary 3 A.Points)
  obtain ⟨a, h1, hmul, hinv, _⟩ := geometricMarkedTowerAction A analytic
  refine ⟨a, h1, hmul, ?_⟩
  intro σ
  rw [hinv, ← actualThreeMarkedKernel A analytic]
  rfl

end Q473Plus.Cad.LevelThree
