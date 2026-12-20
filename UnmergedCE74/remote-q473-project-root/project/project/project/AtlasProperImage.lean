import Q473Plus.Effect.DimensionDrop

namespace Q473Plus.Effect.Payload

theorem atlasProperImage {R S : Type*} [CommRing R] [IsDomain R]
    [CommRing S] [Algebra R S] {D : ℕ}
    (dim : topologicalKrullDim (PrimeSpectrum R) ≤ D)
    (h : ¬ Function.Injective (algebraMap R S)) :
    ∃ a : R, a ≠ 0 ∧ algebraMap R S a = 0 ∧
      Set.range (PrimeSpectrum.comap (algebraMap R S)) ⊆ PrimeSpectrum.zeroLocus {a} ∧
      topologicalKrullDim ↥(PrimeSpectrum.zeroLocus ({a} : Set R)) < D := by
  unfold Function.Injective at h
  push Not at h
  obtain ⟨x,y,e,ne⟩ := h
  have ker : algebraMap R S (x-y) = 0 := by rw [map_sub,e,sub_self]
  refine ⟨x-y, sub_ne_zero.mpr ne, ker, ?_, ?_⟩
  · rintro _ ⟨p,rfl⟩ z hz
    obtain rfl : z = x-y := hz
    change algebraMap R S (x-y) ∈ p.asIdeal
    rw [ker]
    exact p.asIdeal.zero_mem
  · have live : (PrimeSpectrum.basicOpen (x-y) : Set (PrimeSpectrum R)).Nonempty := by
      by_contra hn
      rw [Set.not_nonempty_iff_eq_empty] at hn
      change (PrimeSpectrum.basicOpen (x-y) : Set (PrimeSpectrum R)) =
        ((⊥ : TopologicalSpace.Opens (PrimeSpectrum R)) : Set (PrimeSpectrum R)) at hn
      rw [SetLike.coe_set_eq, PrimeSpectrum.basicOpen_eq_bot_iff,
        isNilpotent_iff_eq_zero] at hn
      exact ne (sub_eq_zero.mp hn)
    have eq : PrimeSpectrum.zeroLocus ({x-y} : Set R) =
        (PrimeSpectrum.basicOpen (x-y) : Set (PrimeSpectrum R))ᶜ := by
      ext p
      change p ∈ PrimeSpectrum.zeroLocus ({x-y} : Set R) ↔ ¬ (p ∈ PrimeSpectrum.basicOpen (x-y))
      rw [PrimeSpectrum.mem_basicOpen]
      change ({x-y} : Set R) ⊆ (p.asIdeal : Set R) ↔ ¬ ¬ (x-y ∈ p.asIdeal)
      simp only [not_not, Set.singleton_subset_iff] <;> rfl
    rw [eq]
    exact complement_dim_lt dim (PrimeSpectrum.basicOpen (x-y)).isOpen live

#print axioms atlasProperImage
end Q473Plus.Effect.Payload


