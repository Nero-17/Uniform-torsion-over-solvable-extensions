import Q473Plus.Effect.FractionArithmetic
import Q473Plus.Effect.PacketReturn

namespace Q473Plus.Effect.Payload
open Atlas
variable {K S : Type} [Field K] [Field S] [Algebra K S] {n m : ℕ}

def unpackMonomial (X : Fin m → FractionPair K n) : List ℕ → FractionPair K n
  | [] => FractionPair.coeff 1
  | i :: is => FractionPair.mul (if hi : i < m then X ⟨i,hi⟩ else FractionPair.coeff 0)
      (unpackMonomial X is)

def unpackPolynomial (α : K) (X : Fin m → FractionPair K n) : Poly → FractionPair K n
  | [] => FractionPair.coeff 0
  | z :: zs => FractionPair.add
      (FractionPair.mul (FractionPair.coeff (value α z.2)) (unpackMonomial X z.1))
      (unpackPolynomial α X zs)

def unpackCode (α : K) (X : Fin m → FractionPair K n) (out : Cut) :=
  unpackPolynomial α X out.2

variable (α : K) (X : Fin m → FractionPair K n) (v : Fin n → S)
    (A : Subalgebra K S) (x : Fin m → A) (hx : ∀ i, representsFraction v (X i) (x i : S))

include hx in
theorem unpackMonomial_rep (w : List ℕ) :
    representsFraction v (unpackMonomial X w)
      ((w.map fun i => (List.ofFn fun j => (x j : S))[i]?.getD 0).prod) := by
  induction w with
  | nil => simpa [unpackMonomial] using FractionPair.coeff_rep v (1 : K)
  | cons i w ih =>
    rw [unpackMonomial,List.map_cons,List.prod_cons]
    apply FractionPair.mul_rep _ ih
    by_cases hi : i < m
    · simpa [List.getElem?_ofFn,hi] using hx ⟨i,hi⟩
    · simpa [List.getElem?_ofFn,hi] using FractionPair.coeff_rep v (0 : K)

include hx in
theorem unpackPolynomial_rep (p : Poly) :
    representsFraction v (unpackPolynomial α X p)
      (eval (algebraMap K S α) (List.ofFn fun j => (x j : S)) p) := by
  induction p with
  | nil => simpa [unpackPolynomial,eval] using FractionPair.coeff_rep v (0 : K)
  | cons z zs ih =>
    rw [unpackPolynomial,eval,List.map_cons,List.sum_cons]
    apply FractionPair.add_rep _ ih
    apply FractionPair.mul_rep _ (unpackMonomial_rep X v A x hx z.1)
    simpa only [value_map] using FractionPair.coeff_rep v (value α z.2)

include hx in
theorem unpackCode_correct (out : Cut) :
    representsFraction v (unpackCode α X out) (evaluateRing α (List.ofFn x) out.2 : A).val := by
  change representsFraction v _ (A.val (evaluateRing α (List.ofFn x) out.2))
  rw [evaluateRing_map,List.map_ofFn]
  exact unpackPolynomial_rep α X v A x hx out.2

end Q473Plus.Effect.Payload

