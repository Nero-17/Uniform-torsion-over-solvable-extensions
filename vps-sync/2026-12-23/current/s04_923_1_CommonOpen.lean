import Mathlib

namespace Q473Plus.Effect.FiniteProof.Chart923

open MvPolynomial
variable {R K σ ι : Type*} [CommRing R] [IsDomain R] [Field K]

/-- The numerator polynomials and the common denominator of each chart identity
determine a single principal open.  The designated exponents are unchanged. -/
theorem simultaneousSpecialization
    (s : Finset ι) (p : ι → MvPolynomial σ R)
    (m : ι → σ →₀ ℕ) (d : ι → R)
    (hd : ∀ i ∈ s, d i ≠ 0)
    (hc : ∀ i ∈ s, (p i).coeff (m i) ≠ 0) :
    let a := ∏ i ∈ s, d i * (p i).coeff (m i)
    a ≠ 0 ∧ ∀ φ : R →+* K, φ a ≠ 0 ↔
      ∀ i ∈ s, φ (d i) ≠ 0 ∧
        (MvPolynomial.map φ (p i)).coeff (m i) ≠ 0 := by
  dsimp only
  constructor
  · exact Finset.prod_ne_zero_iff.mpr fun i hi => mul_ne_zero (hd i hi) (hc i hi)
  · intro φ
    simp only [map_prod, map_mul, Finset.prod_ne_zero_iff, mul_ne_zero_iff,
      MvPolynomial.coeff_map]

/-- A coefficient strictly above the chosen exponent cannot appear under
specialization, even when other terms drop out. -/
theorem leadingPreserved
    (s : Finset ι) (p : ι → MvPolynomial σ R)
    (m : ι → σ →₀ ℕ) (d : ι → R)
    (hd : ∀ i ∈ s, d i ≠ 0)
    (hc : ∀ i ∈ s, (p i).coeff (m i) ≠ 0)
    (above : (σ →₀ ℕ) → (σ →₀ ℕ) → Prop)
    (top : ∀ i ∈ s, ∀ n, above (m i) n → (p i).coeff n = 0) :
    ∃ a : R, a ≠ 0 ∧ ∀ φ : R →+* K, φ a ≠ 0 → ∀ i ∈ s,
      φ (d i) ≠ 0 ∧ (MvPolynomial.map φ (p i)).coeff (m i) ≠ 0 ∧
      ∀ n, above (m i) n → (MvPolynomial.map φ (p i)).coeff n = 0 := by
  obtain ⟨ha, h⟩ := simultaneousSpecialization (K := K) s p m d hd hc
  refine ⟨_, ha, ?_⟩
  intro φ hφ i hi
  obtain ⟨hn, hm⟩ := (h φ).mp hφ i hi
  refine ⟨hn, hm, ?_⟩
  intro n ht
  rw [MvPolynomial.coeff_map, top i hi n ht, map_zero]

end Q473Plus.Effect.FiniteProof.Chart923
