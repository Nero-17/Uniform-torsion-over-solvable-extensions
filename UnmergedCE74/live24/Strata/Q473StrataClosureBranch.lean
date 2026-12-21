import Q473StrataClosureN

namespace Q473Plus.Effect.FiniteProof.Strat22
open PrimeSpectrum

theorem genericLocalClosedBranch24 {R X : Type} [CommRing R] [IsDomain R]
    [TopologicalSpace X] (π : X → PrimeSpectrum R) (hπ : Continuous π)
    (good : Set X) (η : PrimeSpectrum R) (hη : η.asIdeal = ⊥)
    (hgood : η ∉ closure (π '' goodᶜ)) (d : η.asIdeal.primeCompl) :
    ∃ c : R, ∃ Z : Set (PrimeSpectrum R),
      Z = (basicOpen (c * d.val) : Set (PrimeSpectrum R))ᶜ ∧
      IsClosed Z ∧ Z ⊂ Set.univ ∧ η ∉ Z ∧ IsClosed (π ⁻¹' Z) ∧
      closure (π '' goodᶜ) ⊆ Z ∧
      ∀ x : X, π x ∉ Z → x ∈ good ∧
        IsUnit (algebraMap R (Localization.AtPrime (π x).asIdeal) d.val) := by
  obtain ⟨V,c,_,_,hv,_,hmem,hsub,hu⟩ :=
    genericLocalDenominator21 π good η hη hgood d
  have hc := (basicOpen (c * d.val)).isOpen.isClosed_compl
  refine ⟨c,_,rfl,hc,⟨Set.subset_univ _,?_⟩,fun h => h hmem,hc.preimage hπ,?_,?_⟩
  · intro h
    exact h (Set.mem_univ η) hmem
  · apply closure_minimal _ hc
    rintro _ ⟨x,hx,rfl⟩ h
    exact hx (hv (show x ∈ π ⁻¹' V from hsub h))
  · intro x hx
    have hm : π x ∈ basicOpen (c * d.val) := by
      by_contra h
      exact hx h
    exact ⟨hv (show x ∈ π ⁻¹' V from hsub hm), hu (π x) hm⟩

end Q473Plus.Effect.FiniteProof.Strat22
