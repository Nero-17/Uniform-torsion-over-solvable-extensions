import TateNative100Index
import TateNative95Iso
open Q473.Main Q473.ModelBridge Q473.DepthBridge Q473.PrimeBridge Q473.Variety
namespace Q473Plus.Effect.RankTables
variable {K : Type} [Field K] {n : ℕ} (A : AbelianVariety K)
  (b : (Fin n → ZMod 3) ≃+ ↥(division A.Points 3)) (J : Subgroup (Field.absoluteGaloisGroup K))

theorem frameIndex100 :
    ((geo7Rep A b).ker.comap J.subtype).index =
      Nat.card ((geo7Rep A b).comp J.subtype).range :=
  restrictedIndex100 (geo7Rep A b) J

end Q473Plus.Effect.RankTables
