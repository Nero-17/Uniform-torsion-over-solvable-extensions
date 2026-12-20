import ExactJoinLie19GridPrimary
import Q473Plus.Effect.CatalogTorsion
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000
open Q473Plus.Exact Q473Plus.Exact.Words
namespace Q473Plus.Effect.RankTables
open Q473.Main Q473.ModelBridge Q473.DepthBridge Q473.Variety Q473.PrimeBridge
open Q473.Fields Q473Plus.Lie Q473Plus.Lie.Greenberg CornerTransport
open Q473Plus.Lie.Grid.Model
open Q473.Division Q473.GroupTheory Q473.Rank

theorem tower_greenberg_catalog_primary {g d : ℕ} (theory : ∀ r, Decomposition r)
    (analytic : GeometricUniformisation) (ss : GroundSemisimplicity)
    (poincare : PoincareDecomposition) (quotients : FiniteEtaleQuotients)
    (rank : ℕ → ℕ → ℕ) (tables : ℕ → ℕ → (s : ℕ) → Finset (ProductTable s))
    (coverage : ∀ a b, ∀ j : ProductEntry a b, ∃ k ≤ rank a b,
      ∃ E : Coordinates (1 : productOrder j) k, regularCoefficients E ∈ tables a b k)
    (estimate : ∀ k s, EuclideanVolumeEstimate k s)
    (p h : ℕ) [Fact p.Prime] (ref : FreeLieReferences p) :
    let D := catalogDisc (rank g (d * 3 ^ ((2*g)^4))) (2*g) (tables g (d * 3 ^ ((2*g)^4)))
    let C := catalogDegree (fun a b => rank (2*a) b) (fun a b => tables (2*a) b)
    Primary g d p h (Q473Plus.Lie.Grid.Model.greenbergPrimaryExponent theory C D g d h p) := by
  intro D C
  let uniform := analytic_from_geometric_uniformisation analytic
  let c : IntegralComparison := uniform.1.integral
  let ρ := chosenHomology uniform.1 (g := g) (d := d)
  let T := chosenTorus uniform.1 (g := g) (d := d)
  let b := fun j => homologyCoordinates (T j).rank
  letI : ∀ j : Member g d, Module.Free ℤ (MemberOrder j) :=
    fun j => (endomorphismOrder_free_finite (ρ j) (T j).faithful).1
  letI : ∀ j : Member g d, Module.Finite ℤ (MemberOrder j) :=
    fun j => (endomorphismOrder_free_finite (ρ j) (T j).faithful).2
  refine greenberg_grid_primary theory C D h ref (fun j => torusFamily ρ T j p (b j)) (fun j =>
    Set.range (linComb (basisMatrices ρ b j) :
      (Fin (Module.finrank ℤ (MemberOrder j)) → ℤ_[p]) → Mat (2*g) p)) ?_ ?_
  · exact actual_sandwich ρ T b uniform.1 ss
      (finite_quotients_of_comparison (quotients_of_finite_etale quotients) (fun A => c.complex A))
      p (rank (2*(2*g^2)) (d*p^(2*(2*g)^2))) (tables _ _) (coverage _ _)
      (fun k _ => estimate k) (primaryDepth C D g d p)
      (lt_of_lt_of_le (by decide : 0 < 2) (primaryDepth_spec C D g d p).1)
  · intro j L _ _ O
    have geo := analytic_decomposition_of_isogenies uniform.1
      (isogenyDecomposition_of_geometric analytic
        (fun K _ _ => simpleQuasiInverse (AlgebraicClosure K))
        (geometricIsogenyDecomposition poincare))
      (betti_realization_of_uniform_analytic uniform) g d
    let A := basisMatrices ρ b j
    exact Swap.actual_frame ρ b j (geo j) (Matrix.of fun s t => (A s * A t).trace)
      (fun _ _ => rfl) (member_gram_ne_zero j uniform.1 ss)
      (catalog_member_disc analytic (coverage g (d * 3 ^ ((2*g)^4))) j) L O
end Q473Plus.Effect.RankTables



