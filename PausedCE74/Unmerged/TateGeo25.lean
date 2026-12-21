import TateGeo11

namespace Q473Plus.Cad.LevelThree
open TateFrame Q473.ITateProd Q473Plus.Cad.Fiber7
open Q473.Main Q473.ModelBridge Q473.DepthBridge Q473.PrimeBridge Q473.Variety
open Q473Plus.Effect.RankTables

variable {K : Type} [Field K] [NumberField K]
    (A : AbelianVariety K) (analytic : GeometricUniformisation)

noncomputable def geo25Coordinates (x : geometricTate A 3) : Standard A.dim :=
  (actualThreeMarking A analytic).symm
    (reduceTowerThree ℤ_[3] (primary 3 A.Points) x)

theorem geo25Coordinates_surjective :
    Function.Surjective (geo25Coordinates A analytic) := by
  letI := threeModule ↥(primary 3 A.Points)
  intro v
  obtain ⟨x, hx⟩ := geoTowerThreeSurj A analytic (actualThreeMarking A analytic v)
  exact ⟨x, by unfold geo25Coordinates; rw [hx, LinearEquiv.symm_apply_apply]⟩

theorem geo25UniqueAction (σ : Field.absoluteGaloisGroup K) :
    ∃! b : Standard A.dim ≃ₗ[ZMod 3] Standard A.dim,
      ∀ x : geometricTate A 3,
        geo25Coordinates A analytic (primaryThreeIntRep A σ x) =
          b (geo25Coordinates A analytic x) := by
  obtain ⟨a, _, _, _, h⟩ := geometricMarkedTowerAction A analytic
  refine ⟨(a σ)⁻¹, h σ, ?_⟩
  intro b hb
  apply LinearEquiv.ext
  intro v
  obtain ⟨x, rfl⟩ := geo25Coordinates_surjective A analytic v
  exact (hb x).symm.trans (h σ x)

end Q473Plus.Cad.LevelThree
