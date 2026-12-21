import BettiMarked08
import NearbyPreimage11
import Q473.Limit.IsogenyInput
import Q473Plus.Effect.CatalogCorners
import Q473Plus.Lie.CurriedLattice
namespace Q473Plus.Effect.RankTables
open Q473.Main Q473.ModelBridge Q473.DepthBridge Q473.Variety Q473.Limit Q473.Rank
open CornerTransport Q473Plus.Lie.Nearby Matrix
theorem marked_preimage_stable24 {p m d r n t k : ℕ} [Fact p.Prime]
    {R H : Type} [Ring R] [Module.Free ℤ R] [Module.Finite ℤ R] [AddCommGroup H]
    (ρ : R →+* Module.End ℤ H) (b : H ≃ₗ[ℤ] (Fin n → ℤ))
    (comparison : ComplexComparisonAll) (ss : GroundSemisimplicity)
    (rankCap : ℕ) (catalog : (s : ℕ) → Finset (ProductTable s))
    (coverage : ∀ j : ProductEntry (2*m) d, ∃ u ≤ rankCap,
      ∃ E : Coordinates (1 : productOrder j) u, regularCoefficients E ∈ catalog u)
    (estimate : ∀ u ≤ rankCap, ∀ s, EuclideanVolumeEstimate u s)
    (U : Subgroup (GeneralLinearGroup (Fin n) ℤ_[p])) (ht : t ≤ m)
    (quot : letI := padicBlockAction p (Fin n) (GeneralLinearGroup (Fin n) ℤ_[p]) r
      ∀ S : Set ↥(padicLattice p (Fin r × Fin n)),
        (∃ V : AddSubgroup (Fin r × Fin n → ZMod (p ^ k)),
          ∀ x, padicReduction p (Fin r × Fin n) k x ∈ V ↔ x ∈ S) →
        (∀ z ∈ U, Set.MapsTo (z • ·) S S) →
        ∃ j : ProductEntry (2*m) d, ActualQuotient j.variety ρ b S k t) :

    ∀ N : AddSubgroup (Fin r → Fin n → ZMod (p^k)),
      (∀ z ∈ U, ∀ y ∈ N,
        (fun j => z.val.map (PadicInt.toZModPow (p := p) k) *ᵥ y j) ∈ N) →
      ∃ j : ProductEntry (2*m) d,
        ActualQuotient j.variety ρ b (curriedLattice p (nearbyPreimage11 N)) k t ∧
        ∃ (π t' α : Module.End ℤ_[p] (Fin r × Fin n → ℤ_[p]))
          (c : Fin r → Fin r → Fin (Module.finrank ℤ R) → ℤ_[p]),
          (∀ x, t' (π x) = (p : ℤ_[p])^k • x) ∧
          (∀ y, π (t' y) = (p : ℤ_[p])^k • y) ∧
          (LinearMap.ker (torsionReduction (p^k) π)).comap
            (multipleLattice ℤ_[p] (Fin r × Fin n → ℤ_[p]) (p^k)).mkQ = LinearMap.range t' ∧
          (∀ x, x ∈ LinearMap.range t' ↔ Function.curry x ∈ nearbyPreimage11 N) ∧
          (∀ x, integralBlockAction (fun s => matrixAction ρ b (Module.finBasis ℤ R s))
            (RingHom.id ℤ_[p]) c x = t' (α x)) := by
  intro N stable
  obtain ⟨full,liftStable⟩ := nearby_preimage_full_stable11 N U stable
  exact betti_quotient_marked08 ρ b comparison ss rankCap catalog coverage estimate
    U ht quot (nearbyPreimage11 N) full liftStable

#print axioms marked_preimage_stable24
end Q473Plus.Effect.RankTables
