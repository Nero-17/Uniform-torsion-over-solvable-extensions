import TateGeo11

namespace Q473Plus.Cad.LevelThree
open TateFrame Q473.ITateProd Q473Plus.Cad.Fiber7
open Q473.Main Q473.ModelBridge Q473.DepthBridge Q473.PrimeBridge Q473.Variety
open Q473Plus.Effect.RankTables

theorem geo106MarkedFirst {K : Type} [Field K] [NumberField K]
    (A : AbelianVariety K) (analytic : GeometricUniformisation) :
    letI := threeModule ↥(primary 3 A.Points)
    let m := actualThreeMarking A analytic
    ∃ a : Field.absoluteGaloisGroup K → (Standard A.dim ≃ₗ[ZMod 3] Standard A.dim),
      a 1 = 1 ∧ (∀ σ τ, a (σ * τ) = a τ * a σ) ∧
      (∀ σ, (a σ)⁻¹ = levelThreeMarkedRepresentation (geometricThreeRep A) m σ) ∧
      (∀ σ (t : threePoints ↥(primary 3 A.Points)),
        m.symm (geometricThreeRep A σ t) = ((a σ)⁻¹) (m.symm t)) := by
  letI := threeModule ↥(primary 3 A.Points)
  obtain ⟨a, hone, hmul, hinv, tower⟩ := geometricMarkedTowerAction A analytic
  refine ⟨a, hone, hmul, hinv, ?_⟩
  intro σ t
  obtain ⟨x, rfl⟩ := geoTowerThreeSurj A analytic t
  have h : reduceTowerThree ℤ_[3] (primary 3 A.Points) (primaryThreeIntRep A σ x) =
      geometricThreeRep A σ (reduceTowerThree ℤ_[3] (primary 3 A.Points) x) :=
    Subtype.ext (geometricThreeRep_first A σ x)
  exact (congrArg (actualThreeMarking A analytic).symm h.symm).trans (tower σ x)

end Q473Plus.Cad.LevelThree
