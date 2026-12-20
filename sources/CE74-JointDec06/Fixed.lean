import MetricFixedDegree

namespace Q473Plus.Lie.Primes
open Q473Plus.Effect.RankTables

theorem eigenline_fixed_field {K E G : Type} [Field K] [Field E]
    [Algebra K E] [IsGalois K E] [Group G] [TopologicalSpace G]
    [DiscreteTopology G] (ρ : (E ≃ₐ[K] E) →* G)
    (hc : Continuous ρ) (hs : Function.Surjective ρ)
    (H : Subgroup G) {B : ℕ} (hi : H.index ≤ B)
    {V : Type} (A : G → V → V) (line : Set V)
    (stable : ∀ u ∈ H, Set.MapsTo (A u) line line) :
    ∃ F : IntermediateField K E, FiniteDimensional K F ∧
      F.fixingSubgroup = H.comap ρ ∧ Module.finrank K F = H.index ∧
      Module.finrank K F ≤ B ∧
      ∀ σ ∈ F.fixingSubgroup, Set.MapsTo (A (ρ σ)) line line := by
  have ho : IsOpen (H.comap ρ : Set (E ≃ₐ[K] E)) :=
    (isOpen_discrete (H : Set G)).preimage hc
  let Γ : ClosedSubgroup (E ≃ₐ[K] E) :=
    ⟨H.comap ρ, (H.comap ρ).isClosed_of_isOpen ho⟩
  have he : (IntermediateField.fixedField Γ.toSubgroup).fixingSubgroup =
      H.comap ρ := InfiniteGalois.fixingSubgroup_fixedField Γ
  have hd : Module.finrank K ↥(IntermediateField.fixedField Γ.toSubgroup) =
      H.index := by
    rw [metric_fixed_degree Γ]
    change (H.comap ρ).index = H.index
    exact Subgroup.index_comap_of_surjective _ hs
  refine ⟨_, metric_fixed_finite Γ ho, he, hd, hd.le.trans hi, ?_⟩
  rw [he]
  exact fun σ hσ => stable (ρ σ) hσ

end Q473Plus.Lie.Primes
