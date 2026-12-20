import TateGeo18

namespace Q473Plus.Cad.LevelThree
open TateFrame Q473.ITateProd Q473Plus.Cad.Fiber7
open Q473.Main Q473.ModelBridge Q473.DepthBridge Q473.PrimeBridge Q473.Variety
open Q473Plus.Effect.RankTables

private theorem d09_all_fixed {g : ℕ} {T : Type} [AddCommGroup T] [Module (ZMod 3) T]
    {Γ : Type} [Group Γ] (ρ : Γ →* (T ≃ₗ[ZMod 3] T))
    (m : Marking g T) (σ : Γ) :
    σ ∈ (levelThreeMarkedRepresentation ρ m).ker ↔ ∀ x : T, ρ σ x = x := by
  change levelThreeMarkedRepresentation ρ m σ = 1 ↔ _
  constructor
  · intro h x
    obtain ⟨w, rfl⟩ := m.surjective x
    have hw := DFunLike.congr_fun h w
    change m.symm (ρ σ (m w)) = w at hw
    exact m.symm.injective (hw.trans (m.symm_apply_apply w).symm)
  · intro h
    apply LinearEquiv.ext
    intro w
    change m.symm (ρ σ (m w)) = w
    rw [h, m.symm_apply_apply]

theorem d09_any_geometric_frame_kernel {K : Type} [Field K] [NumberField K]
    (A : AbelianVariety K) (analytic : GeometricUniformisation) :
    letI := threeModule ↥(primary 3 A.Points)
    ∀ m : Marking A.dim ↥(threePoints ↥(primary 3 A.Points)),
      (levelThreeMarkedRepresentation (geometricThreeRep A) m).ker =
        metricLevelStabilizer A 3 := by
  letI := threeModule ↥(primary 3 A.Points)
  intro m
  rw [← actualThreeMarkedKernel A analytic]
  ext σ
  exact (d09_all_fixed (geometricThreeRep A) m σ).trans
    (d09_all_fixed (geometricThreeRep A) (actualThreeMarking A analytic) σ).symm

#print axioms d09_any_geometric_frame_kernel
end Q473Plus.Cad.LevelThree
