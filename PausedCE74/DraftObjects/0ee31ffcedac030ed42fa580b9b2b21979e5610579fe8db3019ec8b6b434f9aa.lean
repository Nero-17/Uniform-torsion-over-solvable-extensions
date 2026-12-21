import SearchRootResidue

namespace Q473Plus.Effect.Degree
open Polynomial

variable {K L J : Type} [Field K] [Field L] [Algebra K L] [FiniteDimensional K L]

theorem chartRemainderZero (z : L) (x : J → Polynomial K) (F : MvPolynomial J K) :
    MvPolynomial.aeval (fun j => Polynomial.aeval z (x j)) F = 0 ↔
      (MvPolynomial.aeval x F) %ₘ (minpoly K z) = 0 := by
  have hz : IsIntegral K z := IsIntegral.of_finite K z
  have comp : (Polynomial.aeval z).comp (MvPolynomial.aeval x) =
      MvPolynomial.aeval (fun j => Polynomial.aeval z (x j)) := by
    ext j
    simp
  rw [← comp, AlgHom.comp_apply, Polynomial.modByMonic_eq_zero_iff_dvd (minpoly.monic hz)]
  constructor
  · exact fun h => minpoly.dvd K z h
  · rintro ⟨q,hq⟩
    rw [hq, map_mul, minpoly.aeval, zero_mul]

theorem chartRemainderTests (z : L) (x : J → Polynomial K)
    (E U : List (MvPolynomial J K)) :
    ((∀ F ∈ E, MvPolynomial.aeval (fun j => Polynomial.aeval z (x j)) F = 0) ∧
     (∀ G ∈ U, MvPolynomial.aeval (fun j => Polynomial.aeval z (x j)) G ≠ 0)) ↔
    ((∀ F ∈ E, (MvPolynomial.aeval x F) %ₘ (minpoly K z) = 0) ∧
     (∀ G ∈ U, (MvPolynomial.aeval x G) %ₘ (minpoly K z) ≠ 0)) := by
  simp only [ne_eq, chartRemainderZero z x]

#print axioms chartRemainderTests
end Q473Plus.Effect.Degree
