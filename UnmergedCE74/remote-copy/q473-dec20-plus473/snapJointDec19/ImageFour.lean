import Q473Plus.Surface.StandardFour

namespace Q473Plus.Surface
open Matrix

theorem imageFour_of_pair {G R : Type*} [Group G] [CommRing R]
    (ρ : G →* Matrix.GeneralLinearGroup (Fin 4) R)
    (pair : ∀ σ : G, ∃ μ : R, ∀ x y,
      standardPair ((ρ σ).val *ᵥ x) ((ρ σ).val *ᵥ y) = μ * standardPair x y) :
    ρ.range ≤ standardFour R := by
  rintro _ ⟨σ, rfl⟩
  exact (standardFour_mem (ρ σ)).mpr (pair σ)

end Q473Plus.Surface
