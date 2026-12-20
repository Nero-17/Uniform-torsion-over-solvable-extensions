import TowerGreenbergCatalog
import TowerDepthSource
import TowerLayerCount
import Q473Plus.Effect.CubeFixed

set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000
open Q473Plus.Exact Q473Plus.Exact.Words
namespace Q473Plus.Effect.RankTables
open Q473.Main Q473.ModelBridge Q473.DepthBridge Q473.Variety Q473.PrimeBridge
open Q473.Fields Q473Plus.Lie Q473Plus.Lie.Greenberg CornerTransport
open Q473Plus.Lie.Grid.Model
open Q473.Division Q473.GroupTheory Q473.Rank

theorem tower_greenberg_count_from_catalog {g d : ℕ}
    (levi : LeviReference) (white : WhiteheadReference)
    (analytic : GeometricUniformisation) (ss : GroundSemisimplicity)
    (poincare : PoincareDecomposition) (quotients : FiniteEtaleQuotients)
    (rank : ℕ → ℕ → ℕ) (tables : ℕ → ℕ → (s : ℕ) → Finset (ProductTable s))
    (coverage : ∀ a b, ∀ j : ProductEntry a b, ∃ k ≤ rank a b,
      ∃ E : Coordinates (1 : productOrder j) k, regularCoefficients E ∈ tables a b k)
    (estimate : ∀ k s, EuclideanVolumeEstimate k s)
    (ref : ∀ p : ℕ, [Fact p.Prime] → FreeLieReferences p)
    (i : Member g d) (h : ℕ) :
    let theory := decomposition_of_references levi white
    let D := catalogDisc (rank g (d * 3 ^ ((2*g)^4))) (2*g) (tables g (d * 3 ^ ((2*g)^4)))
    let C := catalogDegree (fun a b => rank (2*a) b) (fun a b => tables (2*a) b)
    Finite ↥(i.variety.fieldTorsion (solvableLayer i.K h)) ∧
    Nat.card ↥(i.variety.fieldTorsion (solvableLayer i.K h)) ≤
      ∏ p ∈ towerPrimeSet C D g d,
        p^(2*i.variety.dim*Grid.Model.greenbergPrimaryExponent theory C D g d h p) := by
  intro theory D C
  refine tower_layers_count (D := D) analytic ss poincare quotients
    (fun a b => rank (2*a) b) (fun a b => tables (2*a) b)
    (fun a b => coverage (2*a) b) estimate
    (fun j => catalog_member_disc analytic (coverage g (d * 3 ^ ((2*g)^4))) j)
    i h (Grid.Model.greenbergPrimaryExponent theory C D g d h) ?_
  intro p _ hp
  letI : Fact p.Prime := ⟨hp⟩
  exact towerDepth_of_primary hp (tower_greenberg_catalog_primary (g := g) (d := d) theory
    analytic ss poincare quotients rank tables coverage estimate p h (ref p)) i

end Q473Plus.Effect.RankTables

