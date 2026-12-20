import NumericBasis
import Q473Plus.Effect.FiniteRelations
namespace Q473Plus.Effect.Payload
open CategoryTheory AlgebraicGeometry Atlas PrimeSpectrum

theorem numericOpenBasis {K R : Type} [Field K] [CommRing R] [IsNoetherianRing R]
    {n : ℕ} (q : MvPolynomial (Fin n) K →+* R) (surj : Function.Surjective q)
    (U : Set (PrimeSpectrum R)) (op : IsOpen U) :
    ∃ l : ℕ, ∃ f : Fin l → Formula K (Fin n), ∀ x : PrimeSpectrum R,
      x ∈ U ↔ ∃ k, q ((f k).poly id) ∉ x.asIdeal := by
  classical
  obtain ⟨J,hJ⟩ := (isClosed_iff_zeroLocus_ideal _).mp op.isClosed_compl
  obtain ⟨l,b,hb⟩ := Submodule.fg_iff_exists_fin_generating_family.mp
    (IsNoetherian.noetherian J)
  choose p hp using fun i => surj (b i)
  choose f hf using fun i => formula_surj (p i)
  refine ⟨l,f,fun x => ?_⟩
  have mem : x ∈ Uᶜ ↔ ∀ i, q ((f i).poly id) ∈ x.asIdeal := by
    rw [hJ]
    change J ≤ x.asIdeal ↔ _
    rw [← hb,Submodule.span_le]
    simp [hf,hp,Set.range_subset_iff]
  constructor
  · intro hx
    by_contra! hn
    exact (mem.mpr hn) hx
  · rintro ⟨i,hi⟩
    by_contra hn
    exact hi (mem.mp hn i)
end Q473Plus.Effect.Payload

