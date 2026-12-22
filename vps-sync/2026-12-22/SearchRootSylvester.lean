import SearchRootDet
import SearchRootUnivariate
namespace Q473Plus.Effect.FiniteProof.Extend19
open Polynomial
variable {ι K : Type} [Field K]

def derivativeCoeffU (mul : ℕ → ℕ → ℕ) (nat : ℕ → ℕ) (p : UCode ι) (k : ℕ) :=
  mulEquationCode mul (coeffU p (k+1)) [(nat (k+1),[])]

def sylvesterU (mul : ℕ → ℕ → ℕ) (nat : ℕ → ℕ) (p : UCode ι)
    (m n : ℕ) (i j : Fin (m+n)) : EquationCode ι :=
  Fin.addCases (motive := fun _ => EquationCode ι)
    (fun k : Fin m => if k.val ≤ i.val ∧ i.val ≤ k.val+n then
      derivativeCoeffU mul nat p (i.val-k.val) else [])
    (fun k : Fin n => if k.val ≤ i.val ∧ i.val ≤ k.val+m then
      coeffU p (i.val-k.val) else []) j

theorem decodeSylvesterU (c : ℕ → K) (mul : ℕ → ℕ → ℕ) (nat : ℕ → ℕ)
    (hm : ∀ a b, c (mul a b) = c a * c b) (hn : ∀ i, c (nat i) = i)
    (p : UCode ι) (m n : ℕ) :
    Matrix.of (fun i j => decodeEquation c (sylvesterU mul nat p m n i j)) =
      sylvester (evalU c p) (derivative (evalU c p)) m n := by
  ext i j : 1
  induction j using Fin.addCases with
  | left k =>
    simp only [Matrix.of_apply,sylvesterU,sylvester,Fin.addCases_left,Set.mem_Icc]
    split <;> simp [derivativeCoeffU,decodeProduct c mul hm,decodeCoeffU,decodeEquation,
      hn,coeff_derivative,mul_comm]
  | right k =>
    simp only [Matrix.of_apply,sylvesterU,sylvester,Fin.addCases_right,Set.mem_Icc]
    split <;> simp [decodeCoeffU,decodeEquation]

#print axioms decodeSylvesterU
end Q473Plus.Effect.FiniteProof.Extend19
