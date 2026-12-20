import TowerVol24DVRMaps
namespace Q473Plus.Cad

theorem tower_dvr_quotient_exact (K : Type) {R : Type}
    [Field K] [CommRing R] [IsDomain R] [Algebra K R]
    (π : R) (hπ : π ≠ 0) (j : ℕ) :
    ∃ i : (R ⧸ Ideal.span ({π ^ j} : Set R)) →ₗ[K]
        (R ⧸ Ideal.span ({π ^ (j+1)} : Set R)),
      ∃ r : (R ⧸ Ideal.span ({π ^ (j+1)} : Set R)) →ₗ[K]
        (R ⧸ Ideal.span ({π} : Set R)),
      Function.Injective i ∧ Function.Surjective r ∧
        LinearMap.range i = LinearMap.ker r := by
  have kernel (a x : R) :
      Ideal.Quotient.mk (Ideal.span ({a} : Set R)) x = 0 ↔ a ∣ x := by
    rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]
  have action (I : Ideal R) (t : K) (x : R) :
      Ideal.Quotient.mk I (algebraMap K R t * x) = t • Ideal.Quotient.mk I x := by
    rw [← Algebra.smul_def]
    exact map_smul (Ideal.Quotient.mkₐ K I) t x
  refine tower_dvr_principal_exact (K := K) π hπ j
    (Ideal.Quotient.mk (Ideal.span ({π ^ j} : Set R)))
    (Ideal.Quotient.mk (Ideal.span ({π ^ (j+1)} : Set R)))
    (Ideal.Quotient.mk (Ideal.span ({π} : Set R)))
    Ideal.Quotient.mk_surjective Ideal.Quotient.mk_surjective Ideal.Quotient.mk_surjective
    (kernel _) (kernel _) (kernel _) ?_
  intro t
  exact ⟨algebraMap K R t, action _ t, action _ t, action _ t⟩

#print axioms tower_dvr_quotient_exact
end Q473Plus.Cad
