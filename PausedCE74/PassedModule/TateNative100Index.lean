import TateNative98Relative
import TateNative95Iso
open Q473.Main Q473.ModelBridge Q473.DepthBridge Q473.PrimeBridge Q473.Variety
namespace Q473Plus.Effect.RankTables
variable {K : Type} [Field K] {n : ℕ} (A : AbelianVariety K)
  (b : (Fin n → ZMod 3) ≃+ ↥(division A.Points 3)) (J : Subgroup (Field.absoluteGaloisGroup K))

theorem restrictedIndex100 {G B : Type} [Group G] [Group B] (q : G →* B) (U : Subgroup G) :
    (q.ker.comap U.subtype).index = Nat.card (q.comp U.subtype).range := by
  change Nat.card (U ⧸ (q.comp U.subtype).ker) = _
  exact Nat.card_congr (QuotientGroup.quotientKerEquivRange (q.comp U.subtype)).toEquiv

end Q473Plus.Effect.RankTables
