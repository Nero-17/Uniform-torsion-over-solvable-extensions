import MetricClassBoundDegree
import ExactJoinFinite19Slices
namespace Q473Plus.Effect.RankTables
open Q473.Main Q473.ModelBridge Q473.DepthBridge Q473.Variety Q473.PrimeBridge
open Q473.PolarBridge CornerTransport Q473.Polar Coleman Matrix
open Q473.Fields Q473Plus.Lie Q473.Division Q473.GroupTheory Q473.Rank

theorem metric_product_entry (analytic : GeometricUniformisation) (ss : GroundSemisimplicity)
    (count : ℕ → ℕ → ℕ)
    (pp : ∀ {K : Type} [Field K] [NumberField K], AbelianVariety K → Prop)
    (zarhin : ∀ {K : Type} [Field K] [NumberField K] (A : AbelianVariety K), 0 < A.dim →
      ∃ (B : AbelianVariety K) (_ : B.dim = A.dim) (P : BinaryProduct A B)
        (W : FinitePower P.variety 4), pp W.variety)
    (cover : ∀ a b, ∀ t : ProductEntry (8*a) b, 0 < t.variety.dim →
      pp t.variety → fixedTableCoverage t.variety count b)
    (a b : ℕ) (j : ProductEntry a b) :
    ∃ (B : AbelianVariety j.K) (P : BinaryProduct j.variety B)
      (W : FinitePower P.variety 4) (k : ℕ), k ≤ fourthRank (fun m _ => 4*m^2) a b ∧
      ∃ D : Coordinates (1 : groundOrder W.variety) k,
        regularCoefficients D ∈ fourthTables (metricTables count) a b k ∧
          (tableTrace (regularCoefficients D)).det ≠ 0 := by
  refine all_metric_tables (analytic_from_geometric_uniformisation analytic).1 ss count ?_ a b j
  intro x y t ht
  obtain ⟨B,hB,P,W,hpp⟩ := zarhin t.variety ht
  have hd : W.variety.dim = 8*t.variety.dim := by rw [W.dim,P.dim,hB]; omega
  have bound : W.variety.dim ≤ 8*x := hd.le.trans (Nat.mul_le_mul_left _ t.dimension)
  let entry : ProductEntry (8*x) y := ⟨t.K,W.variety,bound,t.degree⟩
  exact ⟨B,hB,P,W,cover x y entry (show 0 < W.variety.dim by omega) hpp⟩

#print axioms metric_product_entry
end Q473Plus.Effect.RankTables
