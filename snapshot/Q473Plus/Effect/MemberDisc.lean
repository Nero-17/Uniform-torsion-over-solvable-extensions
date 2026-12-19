import Q473Plus.Effect.CatalogPrime
namespace Q473Plus.Effect.RankTables
open Q473.Main Q473.ModelBridge Q473.DepthBridge Q473.Variety Q473.PrimeBridge
open Q473.Division Q473.GroupTheory Q473.Rank Q473Plus.Lie.Primes CornerTransport

theorem catalog_member_disc {g d geomCap : ℕ}
    (analytic : GeometricUniformisation)
    {geomCatalog : (s : ℕ) → Finset (ProductTable s)}
    (geomCoverage : ∀ j : ProductEntry g (d * 3 ^ ((2*g)^4)),
      ∃ k ≤ geomCap, ∃ E : Coordinates (1 : productOrder j) k,
        regularCoefficients E ∈ geomCatalog k)
    (j : Member g d) : memberDiscriminant analytic j ≤ catalogDisc geomCap (2*g) geomCatalog := by
  let comparison := (analytic_from_geometric_uniformisation analytic).1
  let r := chosenHomology comparison j
  let T := chosenTorus comparison j
  letI : Module.Free ℤ (MemberOrder j) := (endomorphismOrder_free_finite r T.faithful).1
  letI : Module.Finite ℤ (MemberOrder j) := (endomorphismOrder_free_finite r T.faithful).2
  obtain ⟨k,hk,D,hD⟩ := geometric_table comparison geomCoverage j
  let f := matrixActionRing r (homologyCoordinates T.rank)
  exact (finBasis_disc_le D f).trans (table_disc_le D f hk hD)

end Q473Plus.Effect.RankTables
