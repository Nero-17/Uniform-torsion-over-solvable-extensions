import TateNative7
import Tate102N3
namespace Q473Plus.Cad.Fiber7
open Q473.Main Q473.ModelBridge Q473.DepthBridge Q473.PrimeBridge Q473.Variety
open Q473.ITateProd Q473Plus.Cad.LevelThree Q473Plus.Effect.RankTables

theorem restrictKernelNative6 {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω]
    (L : IntermediateField K Ω)
    (stable : ∀ (σ : Ω ≃ₐ[K] Ω) (x : Ω), x ∈ L → σ x ∈ L) :
    (restrictNative7 L stable).ker = L.fixingSubgroup := by
  ext σ
  rw [mem_ker_restrictNative7_iff, IntermediateField.mem_fixingSubgroup_iff]

theorem restrictFrameNative6 {K : Type} [Field K] [NumberField K]
    (A : AbelianVariety K) (h : GeometricUniformisation)
    (L : IntermediateField K (AlgebraicClosure K))
    (stable : ∀ (σ : AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K)
      (x : AlgebraicClosure K), x ∈ L → σ x ∈ L)
    (hL : L.fixingSubgroup = (metricLevelStabilizer A 3 :
      Subgroup (AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K))) :
    (restrictNative7 L stable).ker = (geo7Rep A (geo12Frame A h)).ker := by
  exact (restrictKernelNative6 L stable).trans (hL.trans (kernel102N3 A h).symm)

end Q473Plus.Cad.Fiber7
