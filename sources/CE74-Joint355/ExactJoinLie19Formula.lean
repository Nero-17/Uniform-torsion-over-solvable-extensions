import ExactJoinLie19Derivative

namespace Q473Plus.Lie.Grid
open Q473Plus.Effect.Atlas MvPolynomial

variable {σ : Type}

def minorSum : List (Formula ℤ σ) → Formula ℤ σ
  | [] => .coeff 0
  | f :: fs => .add f (minorSum fs)

def minorFormula : {m : ℕ} → Matrix (Fin m) (Fin m) (Formula ℤ σ) → Formula ℤ σ
  | 0, _ => .coeff 1
  | m+1, M => minorSum (List.ofFn fun j : Fin (m+1) =>
      .mul (.mul (.coeff ((-1 : ℤ) ^ (j : ℕ))) (M 0 j))
        (minorFormula (M.submatrix Fin.succ j.succAbove)))

theorem minorSum_spec (l : List (Formula ℤ σ)) :
    poly id (minorSum l) = (l.map (poly id)).sum := by
  induction l <;> simp_all [minorSum,poly]

theorem minorFormula_spec {m : ℕ} (M : Matrix (Fin m) (Fin m) (Formula ℤ σ)) :
    poly id (minorFormula M) = (M.map (poly id)).det := by
  induction m with
  | zero => simp [minorFormula,poly]
  | succ m ih =>
    rw [minorFormula, minorSum_spec, List.map_ofFn, List.sum_ofFn, Matrix.det_succ_row_zero]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [Function.comp_apply, poly, id_eq, map_pow, map_neg, map_one, ih]
    rfl

variable [DecidableEq σ]

def minorCode (G : List (Formula ℤ σ)) (cols : List σ) : Formula ℤ σ :=
  if h : G.length = cols.length then
    minorFormula (Matrix.of fun i j : Fin cols.length =>
      formalPartial (cols.get j) (G.get (Fin.cast h.symm i)))
  else .coeff 0

noncomputable def minorValue (G : List (MvPolynomial σ ℤ)) (cols : List σ) :
    MvPolynomial σ ℤ :=
  if h : G.length = cols.length then
    (Matrix.of fun i j : Fin cols.length =>
      pderiv (cols.get j) (G.get (Fin.cast h.symm i))).det
  else 0

theorem minorCode_spec (G : List (Formula ℤ σ)) (cols : List σ) :
    poly id (minorCode G cols) = minorValue (G.map (poly id)) cols := by
  by_cases h : G.length = cols.length
  · rw [minorCode,dite_eq_left h,minorFormula_spec,minorValue,dite_eq_left (by simpa using h)]
    congr 1
    ext i j
    simp [formalPartial_spec]
  · simp [minorCode,minorValue,h,poly]

end Q473Plus.Lie.Grid
