import SearchRootUMul
import SearchRootUVec
namespace Q473Plus.Effect.FiniteProof.Extend19
open Polynomial Degree
variable {ι K : Type} [Field K]

def monicU (ι : Type) (d one : ℕ) : UCode (Fin d ⊕ ι × Fin d) :=
  (d,[(one,[])]) :: vecU d (fun i => [(one,[Sum.inl i])])

def pointU (d one : ℕ) (j : ι) : UCode (Fin d ⊕ ι × Fin d) :=
  vecU d (fun i => [(one,[Sum.inr (j,i)])])

theorem evalMonicU (c : ℕ → K) (one : ℕ) (h1 : c one = 1) (d : ℕ) :
    evalU c (monicU ι d one) = universalMonic K ι d := by
  simp [monicU, evalU, evalU_vecU, decodeEquation, h1, universalMonic]

theorem evalPointU (c : ℕ → K) (one : ℕ) (h1 : c one = 1) (d : ℕ) (j : ι) :
    evalU c (pointU d one j) = universalCoordinates K d j := by
  simp [pointU, evalU_vecU, decodeEquation, h1, universalCoordinates]

def substU (mul : ℕ → ℕ → ℕ) (one d : ℕ) :
    EquationCode ι → UCode (Fin d ⊕ ι × Fin d)
  | [] => []
  | (a,js)::s =>
    js.foldr (fun j v => mulU mul (pointU d one j) v) [(0,[(a,[])])] ++ substU mul one d s

theorem evalSubstU (c : ℕ → K) (mul : ℕ → ℕ → ℕ) (one d : ℕ)
    (hm : ∀ a b, c (mul a b) = c a * c b) (h1 : c one = 1) (s : EquationCode ι) :
    evalU c (substU mul one d s) =
      MvPolynomial.aeval (universalCoordinates K d) (decodeEquation c s) := by
  induction s with
  | nil => simp [substU, evalU, decodeEquation]
  | cons t s ih =>
    obtain ⟨a,js⟩ := t
    rw [substU, evalU_append, ih, decodeEquation, map_add]
    apply congrArg (· + MvPolynomial.aeval (universalCoordinates K d) (decodeEquation c s))
    induction js with
    | nil =>
      simp [evalU, decodeEquation, Polynomial.algebraMap_apply, MvPolynomial.algebraMap_eq]
    | cons j js h =>
      rw [List.foldr_cons, evalU_mulU c mul hm, evalPointU c one h1, h,
        List.map_cons, List.prod_cons]
      simp only [map_mul,MvPolynomial.aeval_X]
      ac_rfl

#print axioms evalSubstU
end Q473Plus.Effect.FiniteProof.Extend19
