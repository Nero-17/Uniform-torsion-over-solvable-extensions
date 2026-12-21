import Mathlib

namespace Q473Plus.Volume

open MvPolynomial PrimeSpectrum

variable {σ k : Type*} [Field k]

theorem root_coordinate_span_prime (i : σ) :
    (Ideal.span ({X i} : Set (MvPolynomial σ k))).IsPrime := by
  have hp : Prime (X i : MvPolynomial σ k) := by apply MvPolynomial.prime_X
  exact (Ideal.span_singleton_prime hp.ne_zero).2 hp

theorem root_coordinate_quotient_irreducible (i : σ) :
    IrreducibleSpace (PrimeSpectrum
      (MvPolynomial σ k ⧸ Ideal.span ({X i} : Set (MvPolynomial σ k)))) := by
  letI : (Ideal.span ({X i} : Set (MvPolynomial σ k))).IsPrime :=
    root_coordinate_span_prime i
  infer_instance

theorem root_coordinate_hyperplane (i : σ) :
    IsIrreducible {p : PrimeSpectrum (MvPolynomial σ k) | X i ∈ p.asIdeal} := by
  let I := Ideal.span ({X i} : Set (MvPolynomial σ k))
  have hp : I.IsPrime := root_coordinate_span_prime i
  have eq : {p : PrimeSpectrum (MvPolynomial σ k) | X i ∈ p.asIdeal} =
      PrimeSpectrum.zeroLocus (I : Set (MvPolynomial σ k)) := by
    ext p
    change X i ∈ p.asIdeal ↔ I ≤ p.asIdeal
    symm
    apply Ideal.span_singleton_le_iff_mem
  rw [eq]
  exact (PrimeSpectrum.isIrreducible_zeroLocus_iff_of_radical I hp.isRadical).2 hp

theorem root_coordinate_zero_set {F : Type*} [Zero F] (i : σ)
    (t : PrimeSpectrum (MvPolynomial σ k) → F)
    (ht : ∀ p, t p = 0 ↔ X i ∈ p.asIdeal) :
    IsIrreducible {p | t p = 0} := by
  have eq : {p | t p = 0} = {p : PrimeSpectrum (MvPolynomial σ k) | X i ∈ p.asIdeal} :=
    Set.ext ht
  rw [eq]
  exact root_coordinate_hyperplane i

end Q473Plus.Volume

