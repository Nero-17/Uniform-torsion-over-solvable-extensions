import Q473Plus.Cad.FramedSpectrum

namespace Q473Plus.Cad

/-- At the marked generic point all the base coordinates lie in the ground field.
Injectivity of the ordered configuration forces the marked index to be fixed. -/
theorem generic_mark_fixed473 {R K L ι : Type} [CommRing R] [Field K] [Field L]
    [Algebra K L] (base : R →+* K) (coordinates : ι → (R →+* L))
    (inj : Function.Injective coordinates) (i j : ι)
    (marked : ∀ r, coordinates i r = algebraMap K L (base r))
    (s : L ≃ₐ[K] L) (equiv : ∀ r, coordinates j r = s (coordinates i r)) :
    j = i := by
  apply inj
  ext r
  rw [equiv, marked, s.commutes]

theorem generic_mark_frame473 {R K L ι H : Type} [CommRing R] [Field K] [Field L]
    [Algebra K L] [Group H] (base : R →+* K) (coordinates : ι → (R →+* L))
    (inj : Function.Injective coordinates) (i : ι)
    (marked : ∀ r, coordinates i r = algebraMap K L (base r))
    (s : L ≃ₐ[K] L) (frame : Frames ι H)
    (equiv : ∀ r, coordinates (frame • i) r = s (coordinates i r))
    (b : ι → H) :
    b (frame • i) * (frameStalk ι H).act frame i * (b i)⁻¹ =
      MulAut.conj (b i) ((frameStalk ι H).act frame i) := by
  simp only [generic_mark_fixed473 base coordinates inj i (frame • i) marked s equiv, MulAut.conj_apply]

end Q473Plus.Cad

