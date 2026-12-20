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
theorem tower24_metric_bounded_layers {g d : ℕ}
    (levi : LeviReference) (white : WhiteheadReference)
    (analytic : GeometricUniformisation) (ss : GroundSemisimplicity)
    (poincare : PoincareDecomposition) (quotients : FiniteEtaleQuotients)
    (count : ℕ → ℕ → ℕ)
    (pp : ∀ {K : Type} [Field K] [NumberField K], AbelianVariety K → Prop)
    (zarhin : ∀ {K : Type} [Field K] [NumberField K] (A : AbelianVariety K), 0 < A.dim →
      ∃ (B : AbelianVariety K) (_ : B.dim = A.dim) (P : BinaryProduct A B)
        (W : FinitePower P.variety 4), pp W.variety)
    (cover : ∀ a b, ∀ t : ProductEntry (8*a) b, 0 < t.variety.dim →
      pp t.variety → fixedTableCoverage t.variety count b)
    (cube : CubeMinimaReference)
    (refs : ∀ p : ℕ, ∀ [Fact p.Prime], GradedFreeLieReferences p)
    (H : ℕ) :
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
  intro theory rank tables families ranks slices D C
  have estimate : ∀ k s, EuclideanVolumeEstimate k s :=
    fun k r => volume_of_hadamard_minkowski (show ∀ w : Fin r → MetricSpaceOf k (EuclideanSpace ℝ (Fin r)), Real.sqrt |(Matrix.gram ℝ w).det| ≤ ∏ i, ‖w i‖ from gram_volume_le) (minkowski_cube cube r _)
  have cov := tower24_coverage rank tables
    (metric_product_entry analytic ss count pp zarhin cover) estimate
  apply tower_greenberg_all_bounded_layers (g := g) (d := d) levi white analytic ss poincare
    quotients ranks slices cov estimate _ H
  intro p inst
  exact (refs p).toFreeLie

#print axioms tower24_metric_bounded_layers
end Q473Plus.Effect.RankTables
