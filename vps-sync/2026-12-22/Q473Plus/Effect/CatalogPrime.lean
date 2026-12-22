import Q473Plus.Effect.GeometricTable
import Q473Plus.Lie.BasisDisc

namespace Q473Plus.Effect.RankTables
open Q473.Main Q473.ModelBridge Q473.DepthBridge Q473.Variety Q473.PrimeBridge
open Q473.Division Q473.GroupTheory Q473.Rank Q473Plus.Lie.Primes CornerTransport

theorem catalog_prime_support {g d : ℕ}
    (analytic : GeometricUniformisation) (ss : GroundSemisimplicity)
    (poincare : PoincareDecomposition) (quotients : FiniteEtaleQuotients)
    (rankCap geomCap : ℕ) (catalog geomCatalog : (s : ℕ) → Finset (ProductTable s))
    (coverage : ∀ j : ProductEntry (2*(2*g*g)) (d*((2*g)^2 * ((2*g)^2).factorial)),
      ∃ k ≤ rankCap, ∃ E : Coordinates (1 : productOrder j) k,
        regularCoefficients E ∈ catalog k)
    (geomCoverage : ∀ j : ProductEntry g (d * 3 ^ ((2*g)^4)),
      ∃ k ≤ geomCap, ∃ E : Coordinates (1 : productOrder j) k,
        regularCoefficients E ∈ geomCatalog k)
    (estimate : ∀ k ≤ rankCap, ∀ s, EuclideanVolumeEstimate k s) :
    Supported g d (max (candidateBound rankCap (2*g^2) catalog)
      (max (catalogDisc geomCap (2*g) geomCatalog) (2*g+1))) := by
  apply effective_prime_support analytic ss poincare quotients rankCap catalog coverage estimate
  intro j
  let comparison := (analytic_from_geometric_uniformisation analytic).1
  let r := chosenHomology comparison j
  let T := chosenTorus comparison j
  letI : Module.Free ℤ (MemberOrder j) := (endomorphismOrder_free_finite r T.faithful).1
  letI : Module.Finite ℤ (MemberOrder j) := (endomorphismOrder_free_finite r T.faithful).2
  obtain ⟨k,hk,D,hD⟩ := geometric_table comparison geomCoverage j
  let f := matrixActionRing r (homologyCoordinates T.rank)
  exact (finBasis_disc_le D f).trans (table_disc_le D f hk hD)

end Q473Plus.Effect.RankTables
