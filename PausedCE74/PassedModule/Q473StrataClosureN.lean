import Q473StrataClosureM
import Q473StrataOpenN

namespace Q473Plus.Effect.FiniteProof.Strat22
open PrimeSpectrum

theorem genericLocalDenominator21 {R X : Type} [CommRing R] [IsDomain R]
    (π : X → PrimeSpectrum R) (good : Set X) (η : PrimeSpectrum R)
    (hη : η.asIdeal = ⊥) (hgood : η ∉ closure (π '' goodᶜ))
    (d : η.asIdeal.primeCompl) :
    ∃ (V : Set (PrimeSpectrum R)) (c : R), IsOpen V ∧ η ∈ V ∧
      π ⁻¹' V ⊆ good ∧ (∀ W : Set (PrimeSpectrum R), IsOpen W →
        π ⁻¹' W ⊆ good → W ⊆ V) ∧
      η ∈ basicOpen (c * d.val) ∧ (basicOpen (c * d.val) : Set (PrimeSpectrum R)) ⊆ V ∧
      ∀ x : PrimeSpectrum R, x ∈ basicOpen (c * d.val) →
        IsUnit (algebraMap R (Localization.AtPrime x.asIdeal) d.val) := by
  have hd : d.val ≠ 0 := fun he => d.property (he.symm ▸ η.asIdeal.zero_mem)
  have proper : closure (π '' goodᶜ) ≠ Set.univ := fun he =>
    hgood (he.symm ▸ Set.mem_univ η)
  obtain ⟨c,_,hn,_,avoid⟩ := avoidBadImagePrincipal21 (π '' goodᶜ) proper d.val hd
  obtain ⟨V,ho,hm,hv,maximal⟩ := Q473.Strata.avoidBadClosure π good η hgood
  refine ⟨V,c,ho,hm,hv,maximal,?_,?_,?_⟩
  · change c * d.val ∉ η.asIdeal
    exact fun he => hn (Ideal.mem_bot.mp (hη.le he))

  · apply maximal _ (basicOpen (c * d.val)).isOpen
    intro y hy
    by_contra bad
    exact (avoid (π y) hy).1 (subset_closure ⟨y,bad,rfl⟩)
  · intro x hx
    exact IsLocalization.map_units (Localization.AtPrime x.asIdeal)
      (⟨d.val,(avoid x hx).2⟩ : x.asIdeal.primeCompl)

end Q473Plus.Effect.FiniteProof.Strat22
