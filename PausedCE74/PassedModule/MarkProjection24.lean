import MarkStable24
import NearbyPreimage11
import Q473.Limit.IsogenyInput
import Q473Plus.Effect.CatalogCorners
import Q473Plus.Lie.CurriedLattice
namespace Q473Plus.Effect.RankTables
open Q473.Main Q473.ModelBridge Q473.DepthBridge Q473.Variety Q473.Limit Q473.Rank
open CornerTransport Q473Plus.Lie.Nearby Matrix
theorem marked_projection_range24 {p m d r n t k : ℕ} [Fact p.Prime]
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

    ∀ (i : Fin n) (N : AddSubgroup (Fin r → Fin n → ZMod (p^k))),
      (∀ a : Fin r → ZMod (p^k), ∃ y ∈ N, ∀ j, y j i = a j) →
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
            (RingHom.id ℤ_[p]) c x = t' (α x)) ∧
          ∀ a : Fin r → ZMod (p^k), ∃ v ∈ LinearMap.range t',
            ∀ j, PadicInt.toZModPow (p := p) k (v (j,i)) = a j := by
  intro i N proj stable
  obtain ⟨j,hj,π,t',α,c,left,right,ker,mark,comp⟩ :=
    marked_preimage_stable24 ρ b comparison ss rankCap catalog coverage estimate
      U ht quot N stable
  refine ⟨j,hj,π,t',α,c,left,right,ker,mark,comp,?_⟩
  intro a
  obtain ⟨y,hy,ha⟩ := proj a
  let v : Fin r × Fin n → ℤ_[p] := fun q => ((y q.1 q.2).val : ℤ_[p])
  have red : (fun j l => PadicInt.toZModPow (p := p) k (v (j,l))) = y := by
    funext j l
    simp only [v, map_natCast, ZMod.natCast_zmod_val]
  refine ⟨v,(mark v).mpr ?_,?_⟩
  · change (fun j l => PadicInt.toZModPow (p := p) k (v (j,l))) ∈ N
    rwa [red]
  · intro j
    exact (congrFun (congrFun red j) i).trans (ha j)

#print axioms marked_projection_range24
end Q473Plus.Effect.RankTables
