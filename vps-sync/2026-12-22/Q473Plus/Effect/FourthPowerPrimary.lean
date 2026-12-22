import Q473Plus.Effect.CatalogPrimary
import Q473Plus.Effect.GroundCornerTables
import Q473Plus.Primary
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000
open Q473Plus.Exact Q473Plus.Exact.Words
namespace Q473Plus.Effect.RankTables
open Q473.Main Q473.ModelBridge Q473.DepthBridge Q473.Variety Q473.PrimeBridge
open Q473.Fields Q473Plus.Lie Q473Plus.Lie.Greenberg CornerTransport
open Q473Plus.Lie.Grid.Model
open Q473.Division Q473.GroupTheory Q473.Rank

theorem fourth_power_primary {g d : ℕ} (theory : ∀ r, Decomposition r) (mb : SectionTheorem)
    (analytic : GeometricUniformisation) (ss : GroundSemisimplicity)
    (poincare : PoincareDecomposition) (quotients : FiniteEtaleQuotients)
    (rank : ℕ → ℕ → ℕ) (tables : ℕ → ℕ → (s : ℕ) → Finset (ProductTable s))

    (ambient : ∀ a b, ∀ j : ProductEntry a b,
      ∃ (B : AbelianVariety j.K) (P : BinaryProduct j.variety B)
        (W : FinitePower P.variety 4) (k : ℕ), k ≤ rank a b ∧
        ∃ D : Coordinates (1 : groundOrder W.variety) k,
          regularCoefficients D ∈ tables a b k ∧ (tableTrace (regularCoefficients D)).det ≠ 0)
    (estimate : ∀ k s, EuclideanVolumeEstimate k s)
    (p h : ℕ) [Fact p.Prime] (ref : FreeLieReferences p) :
    let families := fun a b => cornerCatalog (rank a b) (tables a b)
    let ranks := fun a b => (families a b).sup Sigma.fst
    let slices := fun a b => tableSlice (families a b)
    let D := catalogDisc (ranks g (d * 3 ^ ((2*g)^4))) (2*g) (slices g (d * 3 ^ ((2*g)^4)))
    let C := catalogDegree (fun a b => ranks (2*a) b) (fun a b => slices (2*a) b)
    Primary g d p h (Q473Plus.Lie.Grid.Model.primaryExponent theory mb C D g d h p) := by
  intro families ranks slices D C
  have cov : ∀ a b, ∀ j : ProductEntry a b, ∃ k ≤ ranks a b,
      ∃ E : Coordinates (1 : productOrder j) k, regularCoefficients E ∈ slices a b k := by
    intro a b j
    obtain ⟨B,P,W,k,hk,F,mem,nz⟩ := ambient a b j
    exact ground_corner_tables j (tables a b) estimate W.variety
      ((GroundFactor.left P).trans (GroundFactor.first W)) F hk mem nz
  exact catalog_primary (g := g) (d := d) theory mb analytic ss poincare quotients
    ranks slices cov estimate p h ref
end Q473Plus.Effect.RankTables

