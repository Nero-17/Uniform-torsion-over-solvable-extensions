import SearchExtend19Surj

namespace Q473Plus.Effect.FiniteProof.Extend19

variable {ι K : Type} [Field K]

def mulTermCode (mul : ℕ → ℕ → ℕ) (a : ℕ) (is : List ι) :
    EquationCode ι → EquationCode ι
  | [] => []
  | (b, js) :: ts => (mul a b, is ++ js) :: mulTermCode mul a is ts

def mulEquationCode (mul : ℕ → ℕ → ℕ) (s t : EquationCode ι) : EquationCode ι :=
  s.flatMap fun p => mulTermCode mul p.1 p.2 t

variable (c : ℕ → K) (mul : ℕ → ℕ → ℕ) (hm : ∀ i j, c (mul i j) = c i * c j)
include hm

theorem decodeTermProduct (a : ℕ) (is : List ι) (ts : EquationCode ι) :
    decodeEquation c (mulTermCode mul a is ts) =
      (MvPolynomial.C (c a) *
        (is.map (fun i => MvPolynomial.X i : ι → MvPolynomial ι K)).prod) *
      decodeEquation c ts := by
  induction ts with
  | nil => simp [mulTermCode, decodeEquation]
  | cons t ts ih =>
    rcases t with ⟨b, js⟩
    simp only [mulTermCode, decodeEquation, ih, hm, map_mul, List.map_append, List.prod_append]
    ring

theorem decodeProduct (s t : EquationCode ι) :
    decodeEquation c (mulEquationCode mul s t) = decodeEquation c s * decodeEquation c t := by
  unfold mulEquationCode
  induction s with
  | nil => simp [decodeEquation]
  | cons p s ih =>
    obtain ⟨a,is⟩ := p
    simp only [List.flatMap_cons, decodeAppend, decodeTermProduct c mul hm, ih,
      decodeEquation, add_mul]

#print axioms decodeProduct
end Q473Plus.Effect.FiniteProof.Extend19
