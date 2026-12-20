import SearchRootArithmetic
namespace Q473Plus.Effect.FiniteProof.Extend19
variable {ι K : Type} [Field K]

def prodCodes (mul : ℕ → ℕ → ℕ) (one : ℕ)
    (s : List (EquationCode ι)) : EquationCode ι :=
  s.foldr (mulEquationCode mul) [(one, [])]

theorem decodeProdCodes (c : ℕ → K) (mul : ℕ → ℕ → ℕ) (one : ℕ)
    (hm : ∀ i j, c (mul i j) = c i * c j) (h1 : c one = 1)
    (s : List (EquationCode ι)) :
    decodeEquation c (prodCodes mul one s) = (s.map (decodeEquation c)).prod := by
  induction s with
  | nil => simp [prodCodes, decodeEquation, h1]
  | cons p s ih =>
    change decodeEquation c (mulEquationCode mul p (prodCodes mul one s)) =
      (List.map (decodeEquation c) (p :: s)).prod
    rw [decodeProduct c mul hm, ih, List.map_cons, List.prod_cons]

def sumCodes (s : List (EquationCode ι)) : EquationCode ι := s.flatten

theorem decodeSumCodes (c : ℕ → K) (s : List (EquationCode ι)) :
    decodeEquation c (sumCodes s) = (s.map (decodeEquation c)).sum := by
  induction s with
  | nil => simp [sumCodes, decodeEquation]
  | cons p s ih =>
    change decodeEquation c (p ++ sumCodes s) =
      decodeEquation c p + (s.map (decodeEquation c)).sum
    rw [decodeAppend, ih]

theorem decodeSumCodesFinRange (c : ℕ → K) (d : ℕ)
    (f : Fin d → EquationCode ι) :
    decodeEquation c (sumCodes ((List.finRange d).map f)) =
      ∑ i : Fin d, decodeEquation c (f i) := by
  rw [decodeSumCodes]
  induction d with
  | zero => simp
  | succ d ih =>
    rw [List.finRange_succ, Fin.sum_univ_succ]
    simpa only [List.map_cons, List.sum_cons, List.map_map,
      Function.comp_def] using
      congrArg (decodeEquation c (f 0) + ·) (ih (fun i => f i.succ))

#print axioms decodeSumCodesFinRange
#print axioms decodeProdCodes
end Q473Plus.Effect.FiniteProof.Extend19
