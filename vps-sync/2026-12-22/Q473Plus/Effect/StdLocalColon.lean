import Mathlib

namespace Q473Plus.Effect.Atlas.Query

theorem local_colon_iff {R : Type*} [CommRing R] (I : Ideal R) (g : R)
    (p : Ideal R) [p.IsPrime] :
    (∃ s : R, s ∉ p ∧ s * g ∈ I) ↔
      algebraMap R (Localization.AtPrime p) g ∈
        I.map (algebraMap R (Localization.AtPrime p)) := by
  rw [IsLocalization.algebraMap_mem_map_algebraMap_iff p.primeCompl (Localization.AtPrime p)] <;> rfl

end Q473Plus.Effect.Atlas.Query

