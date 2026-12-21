import Mathlib

namespace Q473Plus.Effect.FiniteProof.Strat22
open PrimeSpectrum

/-- The bad image is taken on the base spectrum, over exactly the same
ring as the denominator of the relative minimal polynomial. -/
theorem avoidBadImagePrincipal21 {R : Type} [CommRing R] [IsDomain R]
    (bad : Set (PrimeSpectrum R)) (proper : closure bad ≠ Set.univ)
    (d : R) (hd : d ≠ 0) :
    ∃ c : R, c ≠ 0 ∧ c * d ≠ 0 ∧
      (basicOpen (c * d) : Set (PrimeSpectrum R)).Nonempty ∧
      ∀ x : PrimeSpectrum R, x ∈ basicOpen (c * d) →
        x ∉ closure bad ∧ d ∉ x.asIdeal := by
  classical
  obtain ⟨s,hs⟩ := (PrimeSpectrum.isClosed_iff_zeroLocus_ideal _).mp
    (isClosed_closure : IsClosed (closure bad))
  have hx : ∃ x : PrimeSpectrum R, x ∉ closure bad := by
    by_contra! h
    exact proper (Set.eq_univ_of_forall h)
  obtain ⟨x,hx⟩ := hx
  have hnot : ¬ (↑s : Set R) ⊆ (x.asIdeal : Set R) := by
    intro sub
    apply hx
    rw [hs]
    exact sub
  obtain ⟨c,hc,hcx⟩ := Set.not_subset.mp hnot
  have cn : c ≠ 0 := by
    rintro rfl
    exact hcx (Ideal.zero_mem _)
  have prod := mul_ne_zero cn hd
  refine ⟨c,cn,prod,⟨⟨⊥,inferInstance⟩,?_⟩,?_⟩
  · exact fun hm => prod (Ideal.mem_bot.mp hm)
  · intro y hy
    change c * d ∉ y.asIdeal at hy
    refine ⟨?_,fun hm => hy (Ideal.mul_mem_left _ _ hm)⟩
    intro mem
    rw [hs] at mem
    have sub : (↑s : Set R) ⊆ (y.asIdeal : Set R) := mem
    exact hy (Ideal.mul_mem_right _ _ (sub hc))

end Q473Plus.Effect.FiniteProof.Strat22
