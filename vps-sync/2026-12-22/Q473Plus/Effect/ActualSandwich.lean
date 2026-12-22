import Q473Plus.Lie.PrincipalProduct
import Q473Plus.Effect.CatalogSandwich
import Q473Plus.Lie.GridPrimary
namespace Q473Plus.Effect.RankTables
open Q473.Main Q473.ModelBridge Q473.DepthBridge Q473.Variety Q473.PrimeBridge Q473.Rank
open CornerTransport Q473Plus.Lie Q473Plus.Lie.Primes Matrix
variable {g d : ℕ} {H : Member g d → Type} [∀ i, AddCommGroup (H i)]
    [∀ i : Member g d, Module.Free ℤ (MemberOrder i)]
    [∀ i : Member g d, Module.Finite ℤ (MemberOrder i)]
theorem actual_sandwich
    (ρ : ∀ i : Member g d, MemberOrder i →+* Module.End ℤ (H i))
    (T : ∀ i, TorusAction i (ρ i))
    (b : ∀ i, H i ≃ₗ[ℤ] (Fin (2*g) → ℤ))
    (comparison : ComplexComparisonAll) (ss : GroundSemisimplicity) (quotients : HasFiniteQuotients)
    (p : ℕ) [Fact p.Prime] (rankCap : ℕ) (catalog : (s : ℕ) → Finset (ProductTable s))
    (coverage : ∀ j : ProductEntry (2*(2*g^2)) (d*p^(2*(2*g)^2)), ∃ u ≤ rankCap,
      ∃ E : Coordinates (1 : productOrder j) u, regularCoefficients E ∈ catalog u)
    (estimate : ∀ u ≤ rankCap, ∀ s, EuclideanVolumeEstimate u s)
    (k : ℕ) (hk : 0 < k) (i : Member g d) (r : ℕ) (hr : 1 ≤ r) (hr' : r ≤ 2*g) :
    Nearby.Sandwich (Set.range (linComb (basisMatrices ρ b i) :
      (Fin (Module.finrank ℤ (MemberOrder i)) → ℤ_[p]) → Mat (2*g) p))
      (principalTwo p (2*g) (LayerCoordinates.representation (Gal i.K)
        (torusFamily ρ T i p (b i))).range)
      (p : ℤ_[p]) k (Nat.log p (candidateBound rankCap (2*g^2) catalog)) r := by
  have ht : r*g ≤ 2*g^2 := by
    rw [pow_two,← mul_assoc]
    exact Nat.mul_le_mul_right g hr'
  exact catalog_sandwich (ρ i) (b i) comparison ss rankCap catalog coverage estimate _ ht
    (principalTwo_actual ρ T comparison.integral quotients i p (b i) r hr hr' k hk)
end Q473Plus.Effect.RankTables
