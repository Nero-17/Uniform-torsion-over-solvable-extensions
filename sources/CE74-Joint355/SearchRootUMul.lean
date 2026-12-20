import SearchRootUnivariate
namespace Q473Plus.Effect.FiniteProof.Extend19
open Polynomial
variable {ι K : Type} [Field K]
def mulU (mul : ℕ → ℕ → ℕ) (p q : UCode ι) : UCode ι :=
  p.flatMap fun a => q.map fun b => (a.1 + b.1, mulEquationCode mul a.2 b.2)

theorem evalU_append (c : ℕ → K) (p q : UCode ι) :
    evalU c (p ++ q) = evalU c p + evalU c q := by
  induction p with
  | nil => simp [evalU]
  | cons a p ih =>
    obtain ⟨n, r⟩ := a
    simp only [List.cons_append, evalU, ih, add_assoc]

theorem evalU_mulU (c : ℕ → K) (mul : ℕ → ℕ → ℕ)
    (hm : ∀ a b, c (mul a b) = c a * c b) (p q : UCode ι) :
    evalU c (mulU mul p q) = evalU c p * evalU c q := by
  have row (n : ℕ) (r : EquationCode ι) (s : UCode ι) :
      evalU c (s.map fun b => (n + b.1, mulEquationCode mul r b.2)) =
        C (decodeEquation c r) * X ^ n * evalU c s := by
    induction s with
    | nil => simp [evalU]
    | cons a s ih =>
      obtain ⟨m, t⟩ := a
      simp only [List.map_cons, evalU, ih, decodeProduct c mul hm,
        map_mul, pow_add, mul_add]
      ring
  unfold mulU
  induction p with
  | nil => simp [evalU]
  | cons a p ih =>
    obtain ⟨n, r⟩ := a
    simp only [List.flatMap_cons, evalU_append, row, ih, evalU, add_mul]

#print axioms evalU_mulU
end Q473Plus.Effect.FiniteProof.Extend19
