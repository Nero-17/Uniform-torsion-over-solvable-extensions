import TowerRank6Degree
import TowerPrime7
import Q473Plus.Effect.GroundTableRegular
import Q473Plus.Effect.MemberDisc

namespace Q473Plus.Effect.RankTables
open Q473.Main Q473.ModelBridge Q473.DepthBridge Q473.Variety Q473.PrimeBridge
open Q473.PolarBridge CornerTransport Q473.Polar Coleman Matrix
open Q473.Fields Q473Plus.Lie Q473Plus.Lie.Greenberg Q473Plus.Lie.Grid.Model
open Q473.Division Q473.GroupTheory Q473.Rank

set_option maxHeartbeats 1200000 in
/-- The same table algorithm supplies the ground isogeny and geometric prime bounds. -/
theorem tower_rank_prime {g d : ℕ}
    (analytic : GeometricUniformisation) (ss : GroundSemisimplicity)
    (poincare : PoincareDecomposition) (quotients : FiniteEtaleQuotients)
    (cube : CubeMinimaReference)
    (rank : ℕ → ℕ → ℕ) (tables : ℕ → ℕ → (s : ℕ) → Finset (ProductTable s))
    (coverage : ∀ a b, ∀ j : ProductEntry a b, ∃ k ≤ rank a b,
      ∃ E : Coordinates (1 : productOrder j) k, regularCoefficients E ∈ tables a b k)
    {K : Type} [Field K] [NumberField K]
    (milne : MilneKInverse K) (hd : Module.finrank ℚ K ≤ d)
    {A B : AbelianVariety K} (P : BinaryProduct A B)
    (ha : A.dim ≤ g) (hb : B.dim ≤ g)
    (f : GroundMap A B) (hf : Function.Surjective f.pts) [Finite f.pts.ker] :
    let D := catalogDisc (rank g (d * 3 ^ ((2*g)^4))) (2*g) (tables g (d * 3 ^ ((2*g)^4)))
    let C := catalogDegree (fun a b => rank (2*a) b) (fun a b => tables (2*a) b)
    (∃ t : GroundMap A B, Function.Surjective t.pts ∧ Finite t.pts.ker ∧
      Nat.card t.pts.ker ≤ max 1 (candidateBound (rank (2*g) d) g (tables (2*g) d))) ∧
    (∀ i : Member g d, ∀ p : ℕ, p.Prime → p ∉ towerPrimeSet C D g d →
      ∀ x : i.variety.fieldPoints (solvableClosure i.K), p • x = 0 → x = 0) := by
  intro D C
  constructor
  · refine tower_catalog_ground_degree analytic cube (tables (2*g) d) ?_ milne hd P ha hb f hf
    intro j
    obtain ⟨k,hk,E,hE⟩ := coverage (2*g) d j
    have equiv (U V : Subring (AddMonoid.End j.variety.Points)) (h : U = V) :
        Nonempty (↥U ≃+* ↥V) := by
      subst V
      exact ⟨RingEquiv.refl _⟩
    obtain ⟨φ⟩ := equiv _ _ (ground_fixed j.variety)
    refine ⟨k,hk,pullCoordinates φ E,?_,ground_table_regular
      (analytic_from_geometric_uniformisation analytic).1 ss j.variety _⟩
    rwa [pull_table]
  · exact towerPrime7 (g := g) (d := d) (D := D) analytic ss poincare quotients
      (fun a b => rank (2*a) b) (fun a b => tables (2*a) b)
      (fun a b => coverage (2*a) b) (volume_of_cube cube)
      (catalog_member_disc analytic (coverage g (d * 3 ^ ((2*g)^4))))

end Q473Plus.Effect.RankTables
