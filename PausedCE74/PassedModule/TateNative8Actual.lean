import TateNative8Split
import Q473.Variety.Open
namespace Q473Plus.Cad.Fiber7
open Q473.Main Q473.ModelBridge Q473.DepthBridge Q473.PrimeBridge Q473.Variety
open Q473.ITateProd Q473Plus.Cad.LevelThree Q473Plus.Effect.RankTables

theorem actualSplittingNative8 {K : Type} [Field K] [NumberField K]
    (A : AbelianVariety K) (h : GeometricUniformisation)
 :
    ∃ L : IntermediateField K (AlgebraicClosure K),
      FiniteDimensional K L ∧
      Module.finrank K L ≤ Nat.card ↥(division A.Points 3) ^ Nat.card ↥(division A.Points 3) ∧
      L.fixingSubgroup = (geo7Rep A (geo12Frame A h)).ker ∧
      ∃ stable : ∀ (σ : AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K)
          (x : AlgebraicClosure K), x ∈ L → σ x ∈ L,
        (restrictNative7 L stable).ker = (geo7Rep A (geo12Frame A h)).ker ∧
        ∃ f : (restrictNative7 L stable).range →* Equiv.Perm (Standard A.dim),
          ∀ σ, f ((restrictNative7 L stable).rangeRestrict σ) =
            geo7Rep A (geo12Frame A h) σ :=
  splittingNative8 A h (fun x => A.point_stabilizer_isOpen x.val)

end Q473Plus.Cad.Fiber7
