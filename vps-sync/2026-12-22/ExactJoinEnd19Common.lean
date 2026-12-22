import ExactJoinEnd19Models
import Q473Plus.Effect.ActualSandwich
import Q473Plus.Effect.CatalogPrime

namespace Q473Plus.Effect.RankTables
open Q473.Main Q473.ModelBridge Q473.DepthBridge Q473.Variety Q473.PrimeBridge Q473.Rank
open Q473.PolarBridge Q473.Polar Coleman CornerTransport Q473Plus.Lie Q473Plus.Lie.Primes Matrix
open Q473.Division Q473.GroupTheory

def End19Models (count : ℕ → ℕ → ℕ) (a b : ℕ) : Prop :=
  ∀ j : ProductEntry a b,
    ∃ (B : AbelianVariety j.K) (P : BinaryProduct j.variety B) (W : FinitePower P.variety 4),
      B.dim = j.variety.dim ∧ fixedTableCoverage W.variety count b

noncomputable def end19Tables (count : ℕ → ℕ → ℕ) (a b : ℕ) :=
  cornerCatalog (fourthRank (fun m _ => 4*m^2) a b) (fourthTables (metricTables count) a b)

set_option maxHeartbeats 3000000 in
theorem end19_coverage (analytic : GeometricUniformisation)
    (ss : GroundSemisimplicity) (cube : CubeMinimaReference)
    {count : ℕ → ℕ → ℕ} {a b : ℕ} (models : End19Models count a b)
    (j : ProductEntry a b) :
    ∃ k ≤ (end19Tables count a b).sup Sigma.fst,
      ∃ D : Coordinates (1 : productOrder j) k,
        regularCoefficients D ∈ tableSlice (end19Tables count a b) k := by
  obtain ⟨B,P,W,hB,k,hk,D,mem⟩ := models j
  let comparison := (analytic_from_geometric_uniformisation analytic).1
  obtain ⟨le,hit,reg⟩ := fourth_tables comparison ss (fun m _ => 4*m^2)
    (metricTables count) hB P W (b := b) j.dimension D hk mem
  exact ground_corner_tables j (fourthTables (metricTables count) a b)
    (volume_of_cube cube) W.variety
    ((GroundFactor.left P).trans (GroundFactor.first W)) D le hit reg

#print axioms end19_coverage
end Q473Plus.Effect.RankTables
