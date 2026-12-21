import Legendre473InversePrincipalCover

noncomputable section
namespace Q473.Legendre473
open AlgebraicGeometry

variable {R : Type} [CommRing R]

def fourPrincipalElement (a b c d : R) : Bool × Bool → R
  | (false, false) => a
  | (false, true) => b
  | (true, false) => c
  | (true, true) => d

theorem fourPrincipalSpan (a b c d : R)
    (cover : ∀ P : PrimeSpectrum R, P ∈ PrimeSpectrum.basicOpen a ∨
      P ∈ PrimeSpectrum.basicOpen b ∨ P ∈ PrimeSpectrum.basicOpen c ∨
      P ∈ PrimeSpectrum.basicOpen d) :
    Ideal.span (Set.range (fourPrincipalElement a b c d)) = ⊤ := by
  by_contra h
  obtain ⟨M, hm, hle⟩ := Ideal.exists_le_maximal _ h
  have inc (i : Bool × Bool) : fourPrincipalElement a b c d i ∈ M :=
    hle (Ideal.subset_span (Set.mem_range_self i))
  rcases cover ⟨M, hm.isPrime⟩ with ha | hb | hc | hd
  · exact ha (inc (false, false))
  · exact hb (inc (false, true))
  · exact hc (inc (true, false))
  · exact hd (inc (true, true))

def fourPrincipalOpen (a b c d : R) (i : Bool × Bool) :
    (Spec (CommRingCat.of R)).Opens :=
  PrimeSpectrum.basicOpen (fourPrincipalElement a b c d i)

def fourPrincipalCover (a b c d : R)
    (unitIdeal : Ideal.span (Set.range (fourPrincipalElement a b c d)) = ⊤) :
    (Spec (CommRingCat.of R)).OpenCover where
  I₀ := Bool × Bool
  X i := (fourPrincipalOpen a b c d i).toScheme
  f i := (fourPrincipalOpen a b c d i).ι
  mem₀ := by
    rw [Scheme.presieve₀_mem_precoverage_iff]
    refine ⟨?_, fun i => inferInstanceAs (IsOpenImmersion (fourPrincipalOpen a b c d i).ι)⟩
    intro x
    let P : PrimeSpectrum R := x
    have hex : ∃ i, fourPrincipalElement a b c d i ∉ P.asIdeal := by
      by_contra! h
      have le : Ideal.span (Set.range (fourPrincipalElement a b c d)) ≤ P.asIdeal := by
        apply Ideal.span_le.mpr
        rintro _ ⟨i, rfl⟩
        exact h i
      rw [unitIdeal] at le
      exact P.isPrime.ne_top (top_unique le)
    obtain ⟨i, hi⟩ := hex
    exact ⟨i, ⟨x, hi⟩, rfl⟩

theorem finite_pair_unit_ideal :
    Ideal.span (Set.range (fourPrincipalElement inversePairDX sumPairDen
      inversePairDelta inversePairCubic)) = ⊤ :=
  fourPrincipalSpan (R := sumPairRing) inversePairDX sumPairDen
    inversePairDelta inversePairCubic finite_pair_principal_cover

def finitePairFourOpenCover : (Spec (CommRingCat.of sumPairRing)).OpenCover :=
  fourPrincipalCover inversePairDX sumPairDen inversePairDelta inversePairCubic
    finite_pair_unit_ideal

end Q473.Legendre473
