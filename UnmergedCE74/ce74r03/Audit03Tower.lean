import Audit03
import MetricFieldTower

namespace Q473Plus.Effect.RankTables
open Q473.Main Q473.ModelBridge Q473.DepthBridge Q473.PrimeBridge Q473.Variety

theorem audit03_fixed_field_tower {K : Type} [Field K] [NumberField K]
    (analytic : GeometricUniformisation) (X : AbelianVariety K) (N : ℕ) [NeZero N]
    (d : ℕ) (small : Module.finrank ℚ K ≤ d) :
    let L := IntermediateField.fixedField (metricLevelStabilizer X N)
    FiniteDimensional K ↥L ∧ L.fixingSubgroup = metricLevelStabilizer X N ∧
      ∀ (k : Type) [Field k] [NumberField k] [Algebra k ↥L],
        FiniteDimensional k ↥L ∧ Module.finrank k ↥L ≤
          d * Nat.card ((Fin (2 * X.dim) → ZMod N) ≃ₗ[ZMod N] (Fin (2 * X.dim) → ZMod N)) := by
  let L := IntermediateField.fixedField (metricLevelStabilizer X N)
  obtain ⟨fin, fix, _⟩ := tower74_field_degree analytic X N
  letI : FiniteDimensional K ↥L := fin
  letI : NumberField ↥L := NumberField.of_module_finite K ↥L
  refine ⟨fin, fix, ?_⟩
  intro k _ _ _
  letI : FiniteDimensional k ↥L := Module.Finite.of_restrictScalars_finite ℚ k ↥L
  refine ⟨inferInstance, ?_⟩
  calc
    Module.finrank k ↥L ≤ Module.finrank ℚ k * Module.finrank k ↥L :=
      Nat.le_mul_of_pos_left _ (Module.finrank_pos : 0 < Module.finrank ℚ k)
    _ = Module.finrank ℚ ↥L := Module.finrank_mul_finrank ℚ k ↥L
    _ ≤ _ := audit03_level_degree analytic X N d small

#print axioms audit03_fixed_field_tower
end Q473Plus.Effect.RankTables
