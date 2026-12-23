import Mathlib

namespace Q473.Artin2574

variable (K D : Type*) [Field K] [CommRing D] [Algebra K D] [FiniteDimensional K D]

/-- No nontriviality assumption on D. For the zero ring the product is empty. -/
theorem artinProduct :
    Finite (PrimeSpectrum D) ∧
    (∀ p : PrimeSpectrum D, FiniteDimensional K (Localization.AtPrime p.asIdeal)) ∧
    ∃ decomp : D ≃ₗ[K] (∀ p : PrimeSpectrum D, Localization.AtPrime p.asIdeal),
      ∀ (x : D) (p : PrimeSpectrum D),
        decomp x p = algebraMap D (Localization.AtPrime p.asIdeal) x := by
  letI : IsArtinianRing D := IsArtinianRing.of_finite K D
  refine ⟨inferInstance, ?_, ?_⟩
  · intro p
    exact Module.Finite.of_surjective
      (Algebra.algHom K D (Localization.AtPrime p.asIdeal)).toLinearMap
      (IsArtinianRing.localization_surjective p.asIdeal.primeCompl
        (Localization.AtPrime p.asIdeal))
  · refine ⟨((PrimeSpectrum.toPiLocalizationEquiv D).restrictScalars K).toLinearEquiv, ?_⟩
    intro x p
    rfl

end Q473.Artin2574
