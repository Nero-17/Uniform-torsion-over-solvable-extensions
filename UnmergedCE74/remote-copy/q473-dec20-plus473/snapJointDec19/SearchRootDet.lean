import SearchRootLists
namespace Q473Plus.Effect.FiniteProof.Extend19
variable {ι K : Type} [Field K]

def detCode (mul : ℕ → ℕ → ℕ) (sgn : ℕ → ℕ) :
    (d : ℕ) → (Fin d → Fin d → EquationCode ι) → EquationCode ι
  | 0, _ => [(sgn 0,[])]
  | n + 1, A =>
    sumCodes ((List.finRange (n + 1)).map fun j =>
      mulEquationCode mul [(sgn j.val,[])]
        (mulEquationCode mul (A 0 j)
          (detCode mul sgn n (fun i k => A i.succ (j.succAbove k)))))

theorem decodeDetCode (c : ℕ → K) (mul : ℕ → ℕ → ℕ) (sgn : ℕ → ℕ)
    (hm : ∀ i j, c (mul i j) = c i * c j) (hs : ∀ i, c (sgn i) = (-1)^i)
    (d : ℕ) (A : Fin d → Fin d → EquationCode ι) :
    decodeEquation c (detCode mul sgn d A) =
      (Matrix.of (fun i j => decodeEquation c (A i j))).det := by
  induction d with
  | zero => simp [detCode, decodeEquation, hs, Matrix.det_isEmpty]
  | succ n ih =>
    rw [detCode, decodeSumCodesFinRange, Matrix.det_succ_row_zero]
    apply Finset.sum_congr rfl
    intro j _
    rw [decodeProduct c mul hm, decodeProduct c mul hm, ih]
    simp only [decodeEquation, hs, map_pow, map_neg, map_one, List.map_nil,
      List.prod_nil, mul_one, add_zero, Matrix.of_apply, mul_assoc]
    <;> rfl

#print axioms decodeDetCode
end Q473Plus.Effect.FiniteProof.Extend19
