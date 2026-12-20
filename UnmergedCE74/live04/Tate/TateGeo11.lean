import TateGeo1
import TateGeo4
import TateGeo6
import Q473TateTowerActual1

namespace Q473Plus.Cad.LevelThree
open TateFrame Q473.ITateProd Q473Plus.Cad.Fiber7
open Q473.Main Q473.ModelBridge Q473.DepthBridge Q473.PrimeBridge Q473.Variety
open Q473Plus.Effect.RankTables

theorem geometricMarkedTowerAction {K : Type} [Field K] [NumberField K]
    (A : AbelianVariety K) (analytic : GeometricUniformisation) :
    letI := threeModule ↥(primary 3 A.Points)
    let m := actualThreeMarking A analytic
    ∃ a : Field.absoluteGaloisGroup K → (Standard A.dim ≃ₗ[ZMod 3] Standard A.dim),
      a 1 = 1 ∧ (∀ σ τ, a (σ * τ) = a τ * a σ) ∧
      (∀ σ, (a σ)⁻¹ = levelThreeMarkedRepresentation (geometricThreeRep A) m σ) ∧
      (∀ σ (x : geometricTate A 3),
        m.symm (reduceTowerThree ℤ_[3] (primary 3 A.Points) (primaryThreeIntRep A σ x)) =
          ((a σ)⁻¹) (m.symm (reduceTowerThree ℤ_[3] (primary 3 A.Points) x))) := by
  letI := threeModule ↥(primary 3 A.Points)
  obtain ⟨a, _, hone, hmul, hinv, hq⟩ :=
    towerThreeFiberRepresentation ℤ_[3] (geoPrimaryThreeSurj A analytic)
      (actualThreeMarking A analytic) (primaryThreeIntRep A) (geometricThreeRep A)
      (geometricThreeRep_first A)
  refine ⟨a, hone, hmul, hinv, ?_⟩
  intro σ x
  exact hq σ (Quotient.mk (tripleRelation (geometricTate A 3)) x)

end Q473Plus.Cad.LevelThree

