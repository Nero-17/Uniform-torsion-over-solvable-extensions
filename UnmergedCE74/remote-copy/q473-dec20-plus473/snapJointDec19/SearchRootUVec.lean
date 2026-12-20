import SearchRootUnivariate
namespace Q473Plus.Effect.FiniteProof.Extend19
open Polynomial
variable {ι K : Type} [Field K]
def vecU (e : ℕ) (v : Fin e → EquationCode ι) : UCode ι :=
  (List.finRange e).map fun i => (i.val, v i)

theorem evalU_vecU (c : ℕ → K) (e : ℕ) (v : Fin e → EquationCode ι) :
    evalU c (vecU e v) =
      Degree.vectorPoly (fun i => decodeEquation c (v i)) := by
  have aux (d : ℕ) (f : Fin d → ℕ × EquationCode ι) :
      evalU c ((List.finRange d).map f) =
        ∑ i : Fin d, C (decodeEquation c (f i).2) * X ^ (f i).1 := by
    induction d with
    | zero => simp [evalU]
    | succ d ih =>
      rw [List.finRange_succ, List.map_cons, List.map_map, Fin.sum_univ_succ]
      change C (decodeEquation c (f 0).2) * X ^ (f 0).1 +
          evalU c ((List.finRange d).map (f ∘ Fin.succ)) = _
      rw [ih (f ∘ Fin.succ)]
      <;> rfl
  exact aux e (fun i => (i.val, v i))

#print axioms evalU_vecU
end Q473Plus.Effect.FiniteProof.Extend19
