import ExactJoinLie19Cotangent
import ExactJoinLie19Rows

namespace Q473Plus.Lie.Greenberg
open IsLocalRing
attribute [local instance] MvPolynomial.algebraMvPolynomial

theorem algebraMap_pderiv_int_rat {σ : Type} (i : σ)
    (a : MvPolynomial σ ℤ) :
    algebraMap (MvPolynomial σ ℤ) (MvPolynomial σ ℚ)
      (MvPolynomial.pderiv i a) =
    MvPolynomial.pderiv i
      (algebraMap (MvPolynomial σ ℤ) (MvPolynomial σ ℚ) a) := by
  change MvPolynomial.map (algebraMap ℤ ℚ) (MvPolynomial.pderiv i a) =
    MvPolynomial.pderiv i (MvPolynomial.map (algebraMap ℤ ℚ) a)
  exact MvPolynomial.pderiv_map.symm

theorem span_toCotangent_eq_top
    {R ι : Type} [CommRing R] [IsLocalRing R]
    (v : ι → maximalIdeal R)
    (hv : Ideal.span (Set.range fun i => (v i : R)) = maximalIdeal R) :
    Submodule.span (ResidueField R)
      (Set.range fun i => (maximalIdeal R).toCotangent (v i)) = ⊤ := by
  let S := Submodule.span (ResidueField R)
    (Set.range fun i => (maximalIdeal R).toCotangent (v i))
  have aux : ∀ a : R, a ∈ Ideal.span (Set.range fun i => (v i : R)) →
      ∃ y : maximalIdeal R, (y : R) = a ∧
        (maximalIdeal R).toCotangent y ∈ S := by
    intro a ha
    induction ha using Submodule.span_induction with
    | mem a ha =>
        obtain ⟨i, rfl⟩ := ha
        exact ⟨v i, rfl, Submodule.subset_span ⟨i, rfl⟩⟩
    | zero => exact ⟨0, rfl, by rw [map_zero]; exact S.zero_mem⟩
    | add a b _ _ ha hb =>
        obtain ⟨y, rfl, hy⟩ := ha
        obtain ⟨z, rfl, hz⟩ := hb
        exact ⟨y + z, rfl, by rw [map_add]; exact S.add_mem hy hz⟩
    | smul a b _ hb =>
        obtain ⟨y, rfl, hy⟩ := hb
        refine ⟨a • y, rfl, ?_⟩
        rw [map_smul]
        exact (S.restrictScalars R).smul_mem a hy
  apply top_unique
  intro z _
  obtain ⟨x, rfl⟩ := (maximalIdeal R).toCotangent_surjective z
  obtain ⟨y, hy, hmem⟩ := aux (x : R) (by rw [hv]; exact x.property)
  have heq : y = x := Subtype.ext hy
  exact heq ▸ hmem

end Q473Plus.Lie.Greenberg
