import TowerActualFinite

set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000
open Q473Plus.Exact Q473Plus.Exact.Words
namespace Q473Plus.Effect.RankTables
open Q473.Main Q473.ModelBridge Q473.DepthBridge Q473.Variety Q473.PrimeBridge
open Q473.Fields Q473Plus.Lie Q473Plus.Lie.Greenberg CornerTransport
open Q473Plus.Lie.Grid.Model
open Q473.Division Q473.GroupTheory Q473.Rank

theorem towerCount_joint_spectrum {g d : ℕ}
    (levi : LeviReference) (white : WhiteheadReference) (mb : SectionTheorem)
    (analytic : GeometricUniformisation) (ss : GroundSemisimplicity)
    (poincare : PoincareDecomposition) (quotients : FiniteEtaleQuotients)
    (rank : ℕ → ℕ → ℕ) (tables : ℕ → ℕ → (s : ℕ) → Finset (ProductTable s))
    (coverage : ∀ a b, ∀ j : ProductEntry a b, ∃ k ≤ rank a b,
      ∃ E : Coordinates (1 : productOrder j) k, regularCoefficients E ∈ tables a b k)
    (estimate : ∀ k s, EuclideanVolumeEstimate k s)
    (ref : ∀ p : ℕ, [Fact p.Prime] → FreeLieReferences p)
    (H : ℕ) :
    (∀ (i : Member g d) (h : ℕ), h ≤ H →
      Finite ↥(i.variety.fieldTorsion (solvableLayer i.K h))) ∧
    Set.Finite {n : ℕ | ∃ (i : Member g d) (h : ℕ), h ≤ H ∧
      Nat.card ↥(i.variety.fieldTorsion (solvableLayer i.K h)) = n} := by
  have bounds := towerCount_all_bounded_layers (g := g) (d := d) levi white mb
    analytic ss poincare quotients rank tables coverage estimate ref H
  refine ⟨fun i h hh => (bounds i h hh).1, ?_⟩
  let theory := decomposition_of_references levi white
  let D := catalogDisc (rank g (d * 3 ^ ((2*g)^4))) (2*g) (tables g (d * 3 ^ ((2*g)^4)))
  let C := catalogDegree (fun a b => rank (2*a) b) (fun a b => tables (2*a) b)
  refine (Set.finite_Iic ((Finset.range (H+1)).sup (fun j =>
    ∏ p ∈ towerPrimeSet C D g d,
      p^(2*g*Grid.Model.primaryExponent theory mb C D g d j p)))).subset ?_
  rintro n ⟨i, h, hh, rfl⟩
  exact (bounds i h hh).2

end Q473Plus.Effect.RankTables
