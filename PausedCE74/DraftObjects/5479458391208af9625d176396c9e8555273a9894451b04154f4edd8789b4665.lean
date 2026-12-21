import Q473.Limit.IsogenyInput
import Q473Plus.Effect.CatalogCorners
import Q473Plus.Lie.CurriedLattice
namespace Q473Plus.Effect.RankTables
open Q473.Main Q473.ModelBridge Q473.DepthBridge Q473.Variety Q473.Limit Q473.Rank
open CornerTransport Q473Plus.Lie.Nearby Matrix
theorem betti_quotient_joint07 {p m d r n t k : ℕ} [Fact p.Prime]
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

    ∀ W : AddSubgroup (Fin r → Fin n → ℤ_[p]),
      (∀ x : Fin r → Fin n → ℤ_[p], (p : ℤ_[p])^k • x ∈ W) →
      (∀ z ∈ U, ∀ x ∈ W, (fun i => z.val *ᵥ x i) ∈ W) →
      ∃ j : ProductEntry (2*m) d,
        ActualQuotient j.variety ρ b (curriedLattice p W) k t ∧
        HasIsogenyData (fun s => matrixAction ρ b (Module.finBasis ℤ R s))
          (curriedLattice p W) k (candidateBound rankCap m catalog) := by
  intro W full stable
  obtain ⟨j,hj⟩ := quot (curriedLattice p W) (curried_reduction W full)
    (fun z hz => curried_stable W z (stable z hz))
  obtain ⟨B,_,hc,le⟩ := catalog_bounded_corners comparison ss rankCap catalog coverage estimate j
  obtain ⟨q,q',α,a,c,hl,hr,ha,hb,hk,hm⟩ :=
    hj.toTateQuotient.toCornerQuotient.toIsogenyData hc
  exact ⟨j,hj,q,q',α,a,c,hl,hr,ha,hb.trans (le t ht),hk,hm⟩

#print axioms betti_quotient_joint07
end Q473Plus.Effect.RankTables
