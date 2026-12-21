import G82Frames
import MetricWeilLevel
namespace Q473Plus.Effect.RankTables
open Q473.Main Q473.ModelBridge Q473.DepthBridge Q473.PrimeBridge Q473.Variety Q473.Polar Q473Plus.Effect.Coleman
theorem g85_real_frames {K : Type} [Field K] {X : AbelianVariety K} (B : BinaryProduct X X) (P : BinaryProduct B.variety B.variety) (u : ℕ) {H : Type} [AddCommGroup H] (α β : H ≃+ (↥(division B.variety.Points (3^u)) × ↥(division B.variety.Points (3^u)))) (σ : Field.absoluteGaloisGroup K) :
    let d := divisionPair P.points (3^u)
    (∀ w, σ • (d.symm (α w)).val = (d.symm (α w)).val) ↔ ∀ w, σ • (d.symm (β w)).val = (d.symm (β w)).val := by
  exact fourth_level_frames_fixed_1395 B P u (divisionPair P.points (3 ^ u)) α β σ
end Q473Plus.Effect.RankTables
