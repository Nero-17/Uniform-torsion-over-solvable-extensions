import G82Frames
import MetricWeilLevel

namespace Q473Plus.Effect.RankTables
open Q473.Main Q473.ModelBridge Q473.DepthBridge Q473.PrimeBridge Q473.Variety
open Q473.Polar Q473Plus.Effect.Coleman

variable {K : Type} [Field K] {X : AbelianVariety K}
variable (B : BinaryProduct X X) (P : BinaryProduct B.variety B.variety)
variable (u : ℕ) {H : Type} [AddCommGroup H]
variable (α β : H ≃+ (↥(division B.variety.Points (3^u)) ×
  ↥(division B.variety.Points (3^u))))

def h85Fix : Subgroup (Field.absoluteGaloisGroup K) where
  carrier := {σ | ∀ w, σ • ((divisionPair P.points (3^u)).symm (α w)).val =
    ((divisionPair P.points (3^u)).symm (α w)).val}
  one_mem' := fun _ => one_smul _ _
  mul_mem' := by
    intro a b ha hb w
    rw [mul_smul, hb w, ha w]
  inv_mem' := by
    intro a ha w
    exact inv_smul_eq_iff.mpr (ha w).symm

theorem h85Fix_eq : h85Fix B P u α = h85Fix B P u β := by
  ext σ
  exact fourth_level_frames_fixed_1395 B P u (divisionPair P.points (3^u)) α β σ

end Q473Plus.Effect.RankTables
