import Q473Plus.Effect.UnitCode
import Q473Plus.Effect.ConeQuery
namespace Q473Plus.Effect
open MvPolynomial
variable {K σ : Type} [Field K] [Finite σ] {n : ℕ}

theorem polynomial_unit_certificate (Ω : Type) [Field Ω] [Algebra K Ω] [IsAlgClosed Ω]
    (w : Fin n → MvPolynomial σ K) :
    (¬ ∃ x : σ → Ω, ∀ i, aeval x (w i) = 0) ↔
    ∃ c : Fin n → MvPolynomial σ K, ∑ i, c i * w i = 1 := by
  rw [← Ideal.mem_span_range_iff_exists_fun, ← Ideal.eq_top_iff_one,
    ← Ideal.radical_eq_top, ← vanishingIdeal_zeroLocus_eq_radical (K := Ω),
    Ideal.eq_top_iff_one, mem_vanishingIdeal_iff, zeroLocus_span]
  simp

omit [Finite σ] in
theorem polynomial_unit_transfer {R : Type*} [CommRing R] [Nontrivial R]
    (w c : Fin n → MvPolynomial σ K) (h : ∑ i, c i * w i = 1)
    (φ : MvPolynomial σ K →+* R) : ¬ ∀ i, φ (w i) = 0 := by
  intro hz
  have eq := congrArg φ h
  simp [map_sum,map_mul,hz] at eq

theorem polynomial_unit_code (Ω : Type) [Field Ω] [Algebra K Ω] [IsAlgClosed Ω]
    [DecidableEq (MvPolynomial σ K)] (enum : ℕ → MvPolynomial σ K)
    (onto : Function.Surjective enum) (w : Fin n → MvPolynomial σ K) :
    (∃ k, unitCode enum w k = true) ↔ ¬ ∃ x : σ → Ω, ∀ i, aeval x (w i) = 0 := by
  rw [unitCode_spec (K := K) Ω enum onto w, affine_zero_test Ω,
    Ideal.eq_top_iff_one, Ideal.mem_span_range_iff_exists_fun, polynomial_unit_certificate Ω]
end Q473Plus.Effect
