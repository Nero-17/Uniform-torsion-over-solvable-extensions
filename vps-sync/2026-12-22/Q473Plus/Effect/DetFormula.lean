import Q473Plus.Effect.ZeroCheck
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
namespace Q473Plus.Effect.Payload
open Atlas
variable {K F : Type} [Field K] [CommRing F] [Algebra K F] {n m : ℕ}

def detFormula : {m : ℕ} → Matrix (Fin m) (Fin m) (Formula K (Fin n)) → Formula K (Fin n)
  | 0, _ => .coeff 1
  | m+1, M => sumFormula (List.ofFn fun j : Fin (m+1) =>
      .mul (.mul (.coeff ((-1 : K) ^ (j : ℕ))) (M 0 j))
        (detFormula (M.submatrix Fin.succ j.succAbove)))

private theorem chartExpression_sum (x : Fin n → F) (l : List (Formula K (Fin n))) :
    chartExpression x (sumFormula l) = (l.map (chartExpression x)).sum := by
  induction l <;> simp_all [sumFormula,chartExpression]

theorem detFormula_eval (x : Fin n → F) (M : Matrix (Fin m) (Fin m) (Formula K (Fin n))) :
    chartExpression x (detFormula M) = (M.map (chartExpression x)).det := by
  induction m with
  | zero => simp [detFormula, chartExpression]
  | succ m ih =>
    rw [detFormula, chartExpression_sum, List.map_ofFn, List.sum_ofFn, Matrix.det_succ_row_zero]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [Function.comp_apply, chartExpression, map_pow, map_neg, map_one, ih]
    rfl

end Q473Plus.Effect.Payload
