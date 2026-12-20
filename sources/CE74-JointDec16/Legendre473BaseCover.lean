import Legendre473GlueScheme

namespace Q473.Legendre473
open AlgebraicGeometry CategoryTheory

set_option backward.isDefEq.respectTransparency false

theorem legendre_field_factor {K : Type} [Field K]
    (f : Spec (CommRingCat.of K) ⟶ legendreScheme) :
    ∃ (b : Bool) (g : Spec (CommRingCat.of K) ⟶ Spec (CommRingCat.of (Chart b))),
      g ≫ legendreIn b = f := by
  have h : ∃ b : Bool, f (default : PrimeSpectrum K) ∈ Set.range (legendreIn b) := by
    rcases legendre_jointly_surjective (f (default : PrimeSpectrum K)) with hl | hr
    · exact ⟨false, hl⟩
    · exact ⟨true, hr⟩
  obtain ⟨b, hb⟩ := h
  have hrange : Set.range f ⊆ Set.range (legendreIn b) := by
    rintro _ ⟨p, rfl⟩
    change PrimeSpectrum K at p
    rw [Subsingleton.elim p (default : PrimeSpectrum K)]
    exact hb
  exact ⟨b, IsOpenImmersion.lift (legendreIn b) f hrange,
    IsOpenImmersion.lift_fac (legendreIn b) f hrange⟩

end Q473.Legendre473
