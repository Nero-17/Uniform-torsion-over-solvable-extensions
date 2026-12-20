import SearchRootLists
import SearchRootEquations
namespace Q473Plus.Effect.FiniteProof.Extend19
open Polynomial
variable {ι K : Type} [Field K]

abbrev UCode (ι : Type) := List (ℕ × EquationCode ι)

noncomputable def evalU (c : ℕ → K) : UCode ι → Polynomial (MvPolynomial ι K)
  | [] => 0
  | (n,p)::s => C (decodeEquation c p) * X ^ n + evalU c s

def coeffU (u : UCode ι) (n : ℕ) : EquationCode ι :=
  match u with
  | [] => []
  | (m, p) :: s =>
      if m = n then p ++ coeffU s n else coeffU s n

theorem decodeCoeffU (c : ℕ → K) (u : UCode ι) (n : ℕ) :
    decodeEquation c (coeffU u n) = (evalU c u).coeff n := by
  induction u with
  | nil => simp [coeffU, decodeEquation, evalU]
  | cons t s ih =>
    rcases t with ⟨m, p⟩
    rw [coeffU, evalU, Polynomial.coeff_add, Polynomial.coeff_C_mul_X_pow]
    by_cases h : m = n
    · subst m
      simp [decodeAppend, ih]
    · simp [h, Ne.symm h, ih]

#print axioms decodeCoeffU
end Q473Plus.Effect.FiniteProof.Extend19
