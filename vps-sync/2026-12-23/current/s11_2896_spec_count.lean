import Mathlib

namespace Q473.SpecCount2896
open PrimeSpectrum

variable (R : Type*) [CommRing R] [Countable R] [IsNoetherianRing R]

theorem ideals : Countable (Ideal R) := by
  classical
  apply Function.Surjective.countable (f := fun s : Finset R => Ideal.span (s : Set R))
  intro I
  obtain ⟨s, hs⟩ := IsNoetherian.noetherian I
  exact ⟨s, hs⟩

theorem closed_sets : Countable {Z : Set (PrimeSpectrum R) // IsClosed Z} := by
  letI := ideals R
  let f : Ideal R → {Z : Set (PrimeSpectrum R) // IsClosed Z} :=
    fun I => ⟨zeroLocus I, isClosed_zeroLocus _⟩
  apply Function.Surjective.countable (f := f)
  intro Z
  obtain ⟨I, hI⟩ := (isClosed_iff_zeroLocus_ideal Z.val).mp Z.property
  exact ⟨I, Subtype.ext hI.symm⟩

theorem proper_closed_sets :
    Countable {Z : Set (PrimeSpectrum R) // IsClosed Z ∧ Z ≠ Set.univ} := by
  letI := closed_sets R
  let f : {Z : Set (PrimeSpectrum R) // IsClosed Z ∧ Z ≠ Set.univ} →
      {Z : Set (PrimeSpectrum R) // IsClosed Z} := fun Z => ⟨Z.val, Z.property.1⟩
  have hf : Function.Injective f := by
    intro X Y h
    exact Subtype.ext (congrArg (fun Z : {Z : Set (PrimeSpectrum R) // IsClosed Z} => Z.val) h)
  exact hf.countable

end Q473.SpecCount2896
