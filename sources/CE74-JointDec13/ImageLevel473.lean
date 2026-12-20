import Stab
import ImageDerived473
import ImageFixed473

namespace Q473Plus.Effect.RankTables
open Q473.Main Q473.ModelBridge Q473.DepthBridge Q473.PrimeBridge Q473.Variety
open Q473Plus.Cad

variable {K : Type} [Field K] [NumberField K]
  (analytic : GeometricUniformisation) (A : AbelianVariety K) (N : ℕ) [NeZero N]

include analytic in
theorem tower74_fixed_series (H : Subgroup (Field.absoluteGaloisGroup K))
    (n : ℕ) (x : ↥(division A.Points N)) :
    x.val ∈ fixed53 (D H n) ↔
      ∀ σ ∈ imageSeries473 (H.map (tower74_rep A N)) n, σ x = x := by
  rw [← imageDerived473 _ (tower74_open analytic A N)]
  constructor
  · intro hx σ hσ
    obtain ⟨g,hg,rfl⟩ := hσ
    exact Subtype.ext (hx g hg)
  · intro hx g hg
    exact congrArg Subtype.val (hx _ ⟨g,hg,rfl⟩)

include analytic in
theorem tower74_field_degree :
    FiniteDimensional K ↥(IntermediateField.fixedField (metricLevelStabilizer A N)) ∧
    (IntermediateField.fixedField (metricLevelStabilizer A N)).fixingSubgroup =
      metricLevelStabilizer A N ∧
    Module.finrank K ↥(IntermediateField.fixedField (metricLevelStabilizer A N)) =
      Nat.card ↥(tower74_rep A N).range := by
  rw [← tower74_ker]
  have h := metric_image_fixed_field (K := K) (L := AlgebraicClosure K)
    (tower74_rep A N) (tower74_open analytic A N)
  exact ⟨h.1, h.2.1, h.2.2.1⟩

end Q473Plus.Effect.RankTables
