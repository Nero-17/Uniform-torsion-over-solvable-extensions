import Q473Plus.Exact.WeightUniformSmall
import Q473Plus.Lie.GridPower
namespace Q473Plus.Lie.Grid.Model
open Matrix NormedSpace Q473Plus.Exact.Words
noncomputable abbrev matrixOperator (m p : ℕ) [Fact p.Prime] : Mat m p →+* WeightEnd p m :=
  weightOperator p m
variable {m p : ℕ} [Fact p.Prime]
theorem matrixOperator_apply (b : Mat m p) (w : Fin m → ℚ_[p]) :
    matrixOperator m p b w = b.map (algebraMap ℤ_[p] ℚ_[p]) *ᵥ w := rfl
noncomputable def matrixRowMap (v : Fin m → ℤ_[p]) (j : Fin m) :
    WeightEnd p m →L[ℚ_[p]] ℚ_[p] :=
  (ContinuousLinearMap.proj j).comp
    (ContinuousLinearMap.apply ℚ_[p] (Fin m → ℚ_[p]) (fun i => (v i : ℚ_[p])))
theorem matrixRowMap_coord (v : Fin m → ℤ_[p]) (j : Fin m) (b : Mat m p) :
    matrixRowMap v j (matrixOperator m p b) = ((b *ᵥ v) j : ℚ_[p]) := by
  change (b.map (algebraMap ℤ_[p] ℚ_[p]) *ᵥ (fun i => (v i : ℚ_[p]))) j =
    algebraMap ℤ_[p] ℚ_[p] ((b *ᵥ v) j)
  simp only [mulVec,dotProduct,map_sum,map_mul,Matrix.map_apply]
  rfl
end Q473Plus.Lie.Grid.Model
