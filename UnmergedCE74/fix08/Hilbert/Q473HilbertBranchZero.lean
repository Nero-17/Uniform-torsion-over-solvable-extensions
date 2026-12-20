import Q473HilbertProperDrop

open AlgebraicGeometry CategoryTheory
namespace Q473Plus.Effect.Payload

/-- If the image is contained in the zero locus of a nonzero element,
the branch is strictly smaller. Only point injectivity is used. -/
theorem hilbert473_branch_zero_locus_drop
    {K A B : Type} [Field K] [CommRing A] [IsDomain A] [CommRing B] [IsDomain B]
    [Algebra K A] [Algebra K B] [Algebra.FiniteType K A] [Algebra.FiniteType K B]
    (f : A →ₐ[K] B)
    (inj : Function.Injective (PrimeSpectrum.comap f.toRingHom))
    (a : A) (ne : a ≠ 0)
    (zero : ∀ y : PrimeSpectrum B, a ∈ (PrimeSpectrum.comap f.toRingHom y).asIdeal) :
    sSup (hilbert473Lengths B) < sSup (hilbert473Lengths A) := by
  apply hilbert473_proper_image_drop f
  · intro hf
    have ha : f a = 0 := zero ⟨⊥, by infer_instance⟩
    exact ne (hf (ha.trans (map_zero f).symm))
  · intro I J hI hJ lt eq
    let i : PrimeSpectrum B := ⟨I,hI⟩
    let j : PrimeSpectrum B := ⟨J,hJ⟩
    have e : PrimeSpectrum.comap f.toRingHom i = PrimeSpectrum.comap f.toRingHom j :=
      PrimeSpectrum.ext eq
    exact lt.ne (congrArg PrimeSpectrum.asIdeal (inj e))

theorem hilbert473_branch_hits_basic_open
    {K A B : Type} [Field K] [CommRing A] [IsDomain A] [CommRing B] [IsDomain B]
    [Algebra K A] [Algebra K B] [Algebra.FiniteType K A] [Algebra.FiniteType K B]
    (f : A →ₐ[K] B)
    (inj : Function.Injective (PrimeSpectrum.comap f.toRingHom))
    (dim : sSup (hilbert473Lengths A) ≤ sSup (hilbert473Lengths B))
    (a : A) (ne : a ≠ 0) :
    ∃ y : PrimeSpectrum B, PrimeSpectrum.comap f.toRingHom y ∈ PrimeSpectrum.basicOpen a := by
  by_contra bad
  apply (not_lt_of_ge dim)
  apply hilbert473_branch_zero_locus_drop f inj a ne
  intro y
  by_contra hy
  exact bad ⟨y,hy⟩

end Q473Plus.Effect.Payload
