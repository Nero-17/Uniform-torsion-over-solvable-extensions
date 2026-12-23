import Mathlib

namespace Q473.CE74.ClearIdentities923
open MvPolynomial

/-- A single nonzero denominator for all identities, including an empty
index type and polynomials with empty support. -/
theorem clearIdentities (R : Type*) [CommRing R] [IsDomain R]
    {K : Type*} [Field K] [Algebra R K] [IsFractionRing R K]
    {σ ι : Type*} [Finite ι] (p : ι → MvPolynomial σ K) :
    ∃ d : R, d ≠ 0 ∧ ∃ q : ι → MvPolynomial σ R, ∀ i,
      MvPolynomial.map (algebraMap R K) (q i) = C (algebraMap R K d) * p i := by
  classical
  obtain ⟨d, hd⟩ := IsLocalization.exist_integer_multiples_of_finite
    (nonZeroDivisors R)
    (fun j : Σ i : ι, ↥(p i).support => (p j.1).coeff j.2.val)
  refine ⟨d.val, nonZeroDivisors.ne_zero d.property, ?_⟩
  have lift (i : ι) : C (algebraMap R K d.val) * p i ∈
      Set.range (MvPolynomial.map (σ := σ) (algebraMap R K)) := by
    apply MvPolynomial.mem_range_map_iff_coeffs_subset.mpr
    intro c hc
    obtain ⟨m, hm, rfl⟩ := MvPolynomial.mem_coeffs_iff.mp hc
    rw [MvPolynomial.coeff_C_mul]
    have hs : m ∈ (p i).support := by
      rw [MvPolynomial.mem_support_iff]
      rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_C_mul] at hm
      exact fun he => hm (by rw [he, mul_zero])
    obtain ⟨a, ha⟩ := hd ⟨i, m, hs⟩
    exact ⟨a, ha.trans (Algebra.smul_def d.val ((p i).coeff m))⟩
  exact ⟨fun i => (lift i).choose, fun i => (lift i).choose_spec⟩

#print axioms clearIdentities
end Q473.CE74.ClearIdentities923