import Q473HilbertRemainder

namespace Q473Plus.Effect.Degree
open Polynomial

variable {K J : Type} [Field K] [DecidableEq K]

noncomputable def chartResidueQuery (p : Polynomial K) (E U : List (MvPolynomial J K))
    (x : J → Polynomial K) : Bool :=
  E.all (fun F => decide ((MvPolynomial.aeval x F) %ₘ p = 0)) &&
  U.all (fun G => decide ((MvPolynomial.aeval x G) %ₘ p ≠ 0))

theorem chartResidueQuery_hit {L : Type} [Field L] [Algebra K L]
    [FiniteDimensional K L] (z : L) (E U : List (MvPolynomial J K))
    (candidates : List (J → Polynomial K)) :
    candidates.any (chartResidueQuery (minpoly K z) E U) = true ↔
    ∃ x ∈ candidates,
      (∀ F ∈ E, MvPolynomial.aeval (fun j => Polynomial.aeval z (x j)) F = 0) ∧
      (∀ G ∈ U, MvPolynomial.aeval (fun j => Polynomial.aeval z (x j)) G ≠ 0) := by
  rw [List.any_eq_true]
  apply exists_congr
  intro x
  rw [chartRemainderTests z x E U]
  simp only [chartResidueQuery, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq]

#print axioms chartResidueQuery_hit
end Q473Plus.Effect.Degree
