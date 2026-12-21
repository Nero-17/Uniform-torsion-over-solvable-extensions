import Q473StrataLiftO

namespace Q473Plus.Effect.FiniteProof.Strat22
open Topology

theorem principalInsideImage21 {Y R : Type} [TopologicalSpace Y] [CommRing R]
    (baseChart : Y → PrimeSpectrum R) (emb : IsInducing baseChart)
    (V : Set Y) (op : IsOpen V) (b : Y) (hb : b ∈ V) :
    ∃ s : R, s ∉ (baseChart b).asIdeal ∧
      baseChart ⁻¹' (PrimeSpectrum.basicOpen s : Set (PrimeSpectrum R)) ⊆ V := by
  obtain ⟨W, hw, rfl⟩ := emb.isOpen_iff.mp op
  have mem : baseChart b ∈ W := hb
  rw [PrimeSpectrum.eq_biUnion_of_isOpen hw] at mem
  obtain ⟨s,sub,hs⟩ := Set.mem_iUnion₂.mp mem
  exact ⟨s,hs,Set.preimage_mono sub⟩

theorem principalProjectionWitness21 {X Y R S : Type} [TopologicalSpace X]
    [TopologicalSpace Y] [CommRing R] [CommRing S]
    (π : X → Y) (op : IsOpenMap π) (chart : X → PrimeSpectrum S)
    (cont : Continuous chart) (baseChart : Y → PrimeSpectrum R)
    (emb : IsInducing baseChart) (f : R →+* S) (η : X)
    (aboveBase : baseChart (π η) = PrimeSpectrum.comap f (chart η))
    (B : S) (d : R) (good : B * f d ∉ (chart η).asIdeal) :
    ∃ s : R, s ∉ (baseChart (π η)).asIdeal ∧ f s ≠ 0 ∧
      ∀ b ∈ baseChart ⁻¹' (PrimeSpectrum.basicOpen s : Set (PrimeSpectrum R)),
        ∃ y : X, π y = b ∧ B ∉ (chart y).asIdeal ∧ f d ∉ (chart y).asIdeal := by
  obtain ⟨s, hs, sub⟩ := principalInsideImage21 baseChart emb
    (π '' (chart ⁻¹' (PrimeSpectrum.basicOpen (B * f d) : Set (PrimeSpectrum S))))
    (op _ ((PrimeSpectrum.basicOpen (B * f d)).isOpen.preimage cont))
    (π η) ⟨η, good, rfl⟩
  refine ⟨s, hs, ?_, ?_⟩
  · intro h
    apply hs
    rw [aboveBase]
    change f s ∈ (chart η).asIdeal
    rw [h]
    exact Ideal.zero_mem _
  · intro b hb
    obtain ⟨y, hy, eq⟩ := sub hb
    change B * f d ∉ (chart y).asIdeal at hy
    exact ⟨y, eq, fun h => hy (Ideal.mul_mem_right _ _ h),
      fun h => hy (Ideal.mul_mem_left _ _ h)⟩

#print axioms principalProjectionWitness21
end Q473Plus.Effect.FiniteProof.Strat22

