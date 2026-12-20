import Q473HilbertRemainder

namespace Q473Plus.Effect.Degree
open Polynomial

variable {K J : Type} [Field K] [DecidableEq K] [DecidableEq J]

noncomputable def chartCheck1113 (m : Polynomial K) (x : J → Polynomial K)
    (E U : List (MvPolynomial J K)) : Bool :=
  E.all (fun F => decide ((MvPolynomial.aeval x F) %ₘ m = 0)) &&
  U.all (fun G => decide ((MvPolynomial.aeval x G) %ₘ m ≠ 0))

theorem chartCheck1113_spec {L : Type} [Field L] [Algebra K L] [FiniteDimensional K L]
    (z : L) (m : Polynomial K) (hm : m = minpoly K z) (x : J → Polynomial K)
    (E U : List (MvPolynomial J K)) :
    chartCheck1113 m x E U = true ↔
      ((∀ F ∈ E, MvPolynomial.aeval (fun j => Polynomial.aeval z (x j)) F = 0) ∧
       (∀ G ∈ U, MvPolynomial.aeval (fun j => Polynomial.aeval z (x j)) G ≠ 0)) := by
  rw [chartRemainderTests z x E U, hm]
  simp [chartCheck1113, List.all_eq_true]

#print axioms chartCheck1113_spec
end Q473Plus.Effect.Degree
