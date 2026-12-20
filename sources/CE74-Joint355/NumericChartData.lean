import NumericOpen
namespace Q473Plus.Effect.Payload
open CategoryTheory AlgebraicGeometry Atlas PrimeSpectrum

theorem numericChartEquations {K R : Type} [Field K] [CommRing R]
    {n : ℕ} (q : MvPolynomial (Fin n) K →+* R) (surj : Function.Surjective q) :
    ∃ m : ℕ, ∃ g : Fin m → Formula K (Fin n),
      zeroLocus (Atlas.Query.equations id g : Set (MvPolynomial (Fin n) K)) =
        Set.range (PrimeSpectrum.comap q) := by
  classical
  obtain ⟨m,b,hb⟩ := Submodule.fg_iff_exists_fin_generating_family.mp
    (IsNoetherian.noetherian (RingHom.ker q))
  choose g hg using fun i => formula_surj (b i)
  refine ⟨m,g,?_⟩
  rw [range_comap_of_surjective _ q surj]
  have he : Atlas.Query.equations id g = RingHom.ker q := by
    unfold Atlas.Query.equations
    rw [show (fun i => (g i).poly id) = b from funext hg]
    exact hb
  rw [he]

theorem numericChartData {K R : Type} [Field K] [CommRing R] [IsNoetherianRing R]
    {n : ℕ} (q : MvPolynomial (Fin n) K →+* R) (surj : Function.Surjective q)
    (U : Set (PrimeSpectrum R)) (op : IsOpen U) :
    ∃ m : ℕ, ∃ g : Fin m → Formula K (Fin n),
      zeroLocus (Atlas.Query.equations id g : Set (MvPolynomial (Fin n) K)) =
        PrimeSpectrum.comap q '' Uᶜ := by
  obtain ⟨m,g,hg⟩ := numericChartEquations q surj
  obtain ⟨l,f,hf⟩ := numericOpenBasis q surj U op
  refine ⟨m+l,Fin.append g f,?_⟩
  ext p
  change Atlas.Query.equations id (Fin.append g f) ≤ p.asIdeal ↔ _
  rw [Atlas.Query.equations_append,sup_le_iff]
  change p ∈ zeroLocus (Atlas.Query.equations id g : Set (MvPolynomial (Fin n) K)) ∧
    Atlas.Query.equations id f ≤ p.asIdeal ↔ _
  rw [hg]
  constructor
  · rintro ⟨⟨x,rfl⟩,h⟩
    refine ⟨x,?_,rfl⟩
    intro hx
    obtain ⟨k,hk⟩ := (hf x).mp hx
    exact hk (h (Ideal.subset_span ⟨k,rfl⟩))
  · rintro ⟨x,hx,rfl⟩
    refine ⟨⟨x,rfl⟩,Ideal.span_le.mpr ?_⟩
    rintro _ ⟨k,rfl⟩
    by_contra hk
    exact hx ((hf x).mpr ⟨k,hk⟩)
end Q473Plus.Effect.Payload
