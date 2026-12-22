import TowerEnd24Executable
import MetricBettiDegree
import TowerEnd24Cube
import TowerEnd24Lie
import TowerEnd24Marked
import TowerEnd24Metric
import MetricGramBridge
import TowerEnd24Coverage
import TowerGreenbergFinite
import MetricProductEntry
import ExactJoinTerminal19GreenbergCube
import ExactJoinLie21Complete
open scoped Matrix.Norms.Frobenius
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000
open Q473Plus.Exact Q473Plus.Exact.Words
namespace Q473Plus.Effect.RankTables
open Q473.Main Q473.ModelBridge Q473.DepthBridge Q473.Variety Q473.PrimeBridge
open Q473.Fields Q473Plus.Lie Q473Plus.Lie.Greenberg CornerTransport
open Q473Plus.Lie.Grid.Model
open Q473.Division Q473.GroupTheory Q473.Rank


open Q473.Polar Coleman Matrix
open Q473.PolarBridge
theorem tower24_actual_bounded_layers {g d : ℕ}
    (levi : LeviReference) (white : WhiteheadReference)
    (analytic : GeometricUniformisation) (ss : GroundSemisimplicity)
    (poincare : PoincareDecomposition) (quotients : FiniteEtaleQuotients)
    (Hit : ℕ → ℕ → ℕ → Prop) [∀ m d, DecidablePred (Hit m d)] (cost : ℕ → ℕ → ℕ → ℕ) (existsHit : ∀ m d, ∃ n, Hit m d n)
    (pp : ∀ {K : Type} [Field K] [NumberField K], AbelianVariety K → Prop)
    (zarhin : ∀ {K : Type} [Field K] [NumberField K] (A : AbelianVariety K), 0 < A.dim →
      ∃ (B : AbelianVariety K) (_ : B.dim = A.dim) (P : BinaryProduct A B)
        (W : FinitePower P.variety 4), pp W.variety)
    (actual : ∀ a b, ∀ t : ProductEntry (8*a) b, 0 < t.variety.dim →
      pp t.variety → fixedTableCoverage t.variety (tower24_run_count Hit cost existsHit) b ∧ MetricDegreeAt t.variety (tower24_run_count Hit cost existsHit) b)
    (cube : coordinateCubeMinima24)
    (closed : ∀ p : ℕ, ∀ [Fact p.Prime], ∀ f g : PowerSeries (TwoLetters p), WordHomogeneous f → WordHomogeneous g → LieLogSeries p f → LieLogSeries p g → LieLogSeries p (f*g))
    (H : ℕ) :
    let count := tower24_run_count Hit cost existsHit
    (∀ a b, ∀ t : ProductEntry (8*a) b, 0 < t.variety.dim → pp t.variety → MetricDegreeAt t.variety count b) ∧
    let theory := decomposition_of_references levi white
    let rank := fourthRank (fun m _ => 4*m^2)
    let tables := fourthTables (metricTables count)
    let families := fun a b => cornerCatalog (rank a b) (tables a b)
    let ranks := fun a b => (families a b).sup Sigma.fst
    let slices := fun a b => tableSlice (families a b)
    let D := catalogDisc (ranks g (d * 3 ^ ((2*g)^4))) (2*g) (slices g (d * 3 ^ ((2*g)^4)))
    let C := catalogDegree (fun a b => ranks (2*a) b) (fun a b => slices (2*a) b)
    ∀ (i : Member g d) (h : ℕ), h ≤ H →
      Finite ↥(i.variety.fieldTorsion (solvableLayer i.K h)) ∧
      Nat.card ↥(i.variety.fieldTorsion (solvableLayer i.K h)) ≤
        (Finset.range (H+1)).sup (fun j =>
          ∏ p ∈ towerPrimeSet C D g d,
            p^(2*g*Grid.Model.greenbergPrimaryExponent theory C D g d j p)) := by
  intro count
  refine ⟨fun a b t ht hp => (actual a b t ht hp).2, ?_⟩
  refine tower24_metric_bounded_layers (g := g) (d := d) levi white analytic ss poincare
    quotients count pp zarhin (fun a b t ht hp => (actual a b t ht hp).1)
    (towerEnd24_cube_reference cube) ?_ H
  intro p inst
  exact tower_graded_of_closed (p := p) (closed p)

#print axioms tower24_actual_bounded_layers
end Q473Plus.Effect.RankTables
