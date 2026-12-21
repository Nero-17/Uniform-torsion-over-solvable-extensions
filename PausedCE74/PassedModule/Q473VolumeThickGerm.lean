import Mathlib

namespace Q473Plus.Cad

variable {R : Type*} [CommRing R]

/-- Localizing the thickened ring itself retains nilpotents. -/
theorem volumeThickGerm_injective (A : Type*) [CommRing A] :
    Function.Injective (fun a : A => fun p : PrimeSpectrum A =>
      algebraMap A (Localization.AtPrime p.asIdeal) a) := by
  intro a b hab
  apply sub_eq_zero.mp
  by_contra hn
  let I : Ideal A :=
    { carrier := {s | s * (a - b) = 0}
      zero_mem' := zero_mul _
      add_mem' := by
        intro s t hs ht
        change s * (a - b) = 0 at hs
        change t * (a - b) = 0 at ht
        change (s + t) * (a - b) = 0
        rw [add_mul, hs, ht, zero_add]
      smul_mem' := by
        intro s t ht
        change t * (a - b) = 0 at ht
        change (s * t) * (a - b) = 0
        rw [mul_assoc, ht, mul_zero] }
  have proper : I ≠ ⊤ := by
    intro h
    have h1 : (1 : A) ∈ I := h.symm ▸ (show (1 : A) ∈ (⊤ : Ideal A) from trivial)
    change 1 * (a - b) = 0 at h1
    exact hn (by simpa using h1)
  obtain ⟨M, hM, hIM⟩ := Ideal.exists_le_maximal I proper
  let p : PrimeSpectrum A := ⟨M, hM.isPrime⟩
  have he : algebraMap A (Localization.AtPrime p.asIdeal) (a - b) = 0 := by
    rw [map_sub, sub_eq_zero]
    exact congrFun hab p
  obtain ⟨s, hs⟩ := (IsLocalization.map_eq_zero_iff p.asIdeal.primeCompl
    (Localization.AtPrime p.asIdeal) (a - b)).mp he
  apply s.property
  apply hIM
  change (s : A) * (a - b) = 0
  simpa [mul_comm] using hs

theorem volumeThickGerm_chart_separation (x : R) (m : ℕ)
    (a : R ⧸ Ideal.span ({x ^ m} : Set R))
    (h : ∀ p : PrimeSpectrum (R ⧸ Ideal.span ({x ^ m} : Set R)),
      algebraMap _ (Localization.AtPrime p.asIdeal) a = 0) : a = 0 := by
  apply volumeThickGerm_injective (R ⧸ Ideal.span ({x ^ m} : Set R))
  funext p
  exact (h p).trans (map_zero _).symm

end Q473Plus.Cad
