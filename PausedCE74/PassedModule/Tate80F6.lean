import TateGeo12
import TateGeo7

namespace Q473Plus.Effect.RankTables
open Q473.Main Q473.ModelBridge Q473.DepthBridge Q473.PrimeBridge Q473.Variety
open Q473.ITateProd Q473Plus.Cad.LevelThree Q473Plus.Cad.Fiber7

variable {K : Type} [Field K] [NumberField K] (A : AbelianVariety K)
    (h h' : GeometricUniformisation)

theorem frameKernel80F6 :
    (geo7Rep A (geo12Frame A h)).ker = (geo7Rep A (geo12Frame A h')).ker := by
  exact (geo12_kernel A h).trans (geo12_kernel A h').symm

theorem frameField80F6 :
    IntermediateField.fixedField (geo7Rep A (geo12Frame A h)).ker =
      IntermediateField.fixedField (geo7Rep A (geo12Frame A h')).ker := by
  exact congrArg (fun S : Subgroup (Field.absoluteGaloisGroup K) => IntermediateField.fixedField S) (frameKernel80F6 A h h')

theorem frameRight80F6 (g : Standard A.dim ≃ₗ[ZMod 3] Standard A.dim)
    (s : Field.absoluteGaloisGroup K) :
    let u : Equiv.Perm (Standard A.dim) := g.toAddEquiv.toEquiv
    geo7Rep A (g.toAddEquiv.trans (geo12Frame A h)) s =
      u⁻¹ * geo7Rep A (geo12Frame A h) s * u := by
  apply Equiv.ext
  intro w
  rfl

theorem frameRightField80F6 (g : Standard A.dim ≃ₗ[ZMod 3] Standard A.dim) :
    IntermediateField.fixedField (geo7Rep A (g.toAddEquiv.trans (geo12Frame A h))).ker =
      IntermediateField.fixedField (geo7Rep A (geo12Frame A h')).ker := by
  exact congrArg (fun S : Subgroup (Field.absoluteGaloisGroup K) => IntermediateField.fixedField S)
    ((geo7_kernel A (g.toAddEquiv.trans (geo12Frame A h))).trans (geo12_kernel A h').symm)

end Q473Plus.Effect.RankTables
