import TowerGreenbergDepth
import TowerDepthSource
import Q473Plus.Effect.CubeFixed

set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000
open Q473Plus.Exact Q473Plus.Exact.Words
namespace Q473Plus.Effect.RankTables
open Q473.Main Q473.ModelBridge Q473.DepthBridge Q473.Variety Q473.PrimeBridge
open Q473.Fields Q473Plus.Lie Q473Plus.Lie.Greenberg CornerTransport
open Q473Plus.Lie.Grid.Model
open Q473.Division Q473.GroupTheory Q473.Rank

theorem tower_greenberg_all_bounded_layers {g d : ℕ}
    (levi : LeviReference) (white : WhiteheadReference)
    (analytic : GeometricUniformisation) (ss : GroundSemisimplicity)
    (poincare : PoincareDecomposition) (quotients : FiniteEtaleQuotients)
    (rank : ℕ → ℕ → ℕ) (tables : ℕ → ℕ → (s : ℕ) → Finset (ProductTable s))
    (coverage : ∀ a b, ∀ j : ProductEntry a b, ∃ k ≤ rank a b,
      ∃ E : Coordinates (1 : productOrder j) k, regularCoefficients E ∈ tables a b k)
    (estimate : ∀ k s, EuclideanVolumeEstimate k s)
    (ref : ∀ p : ℕ, [Fact p.Prime] → FreeLieReferences p)
    (H : ℕ) :
    let theory := decomposition_of_references levi white
    let D := catalogDisc (rank g (d * 3 ^ ((2*g)^4))) (2*g) (tables g (d * 3 ^ ((2*g)^4)))
    let C := catalogDegree (fun a b => rank (2*a) b) (fun a b => tables (2*a) b)
    ∀ (i : Member g d) (h : ℕ), h ≤ H →
      Finite ↥(i.variety.fieldTorsion (solvableLayer i.K h)) ∧
      Nat.card ↥(i.variety.fieldTorsion (solvableLayer i.K h)) ≤
        (Finset.range (H+1)).sup (fun j =>
          ∏ p ∈ towerPrimeSet C D g d,
            p^(2*g*Grid.Model.greenbergPrimaryExponent theory C D g d j p)) := by
  intro theory D C i h hh
  obtain ⟨fin, bound⟩ := tower_greenberg_count_from_catalog levi white analytic ss poincare
    quotients rank tables coverage estimate ref i h
  have hd : i.variety.dim ≤ g := by
    rcases i with ⟨K,A,dim,deg,cm⟩
    change A.dim ≤ g
    omega
  refine ⟨fin, bound.trans (le_trans ?_ (Finset.le_sup (f := fun j =>
    ∏ p ∈ towerPrimeSet C D g d,
      p^(2*g*Grid.Model.greenbergPrimaryExponent theory C D g d j p))
    (Finset.mem_range.mpr (Nat.lt_succ_of_le hh))))⟩
  refine Finset.prod_le_prod' fun p hp => ?_
  exact Nat.pow_le_pow_right (towerPrimeSet_spec.mp hp).1.pos
    (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hd))

#print axioms tower_greenberg_catalog_primary
#print axioms tower_greenberg_count_from_catalog
#print axioms tower_greenberg_all_bounded_layers
end Q473Plus.Effect.RankTables

