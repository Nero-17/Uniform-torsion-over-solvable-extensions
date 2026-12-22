import Q473Plus.Effect.StdSparseMul
import Q473Plus.Effect.StdMinorForward
import Q473Plus.Effect.StdMinorBackward
namespace Q473Plus.Effect.Atlas.Query
variable {I Ω : Type} [Field Ω] [CharZero Ω] [Fintype I] {m t r : ℕ}
abbrev Sparse (I : Type) := List (ℚ × (I → ℕ))

def sparseDet : {m : ℕ} → Matrix (Fin m) (Fin m) (Sparse I) → Sparse I
  | 0, _ => [(1,0)]
  | m+1, M => (List.ofFn fun j : Fin (m+1) =>
    sparseMul (sparseMul [((-1)^j.val,0)] (M 0 j))
      (sparseDet (M.submatrix Fin.succ j.succAbove))).flatten

theorem sparseEval_flatten (x : I → Ω) (l : List (Sparse I)) :
    sparseEval x l.flatten = (l.map (sparseEval x)).sum := by
  induction l with
  | nil => simp [sparseEval]
  | cons a l ih => rw [List.flatten_cons,sparseEval_add,ih,List.map_cons,List.sum_cons]

theorem sparseDet_spec (x : I → Ω) (M : Matrix (Fin m) (Fin m) (Sparse I)) :
    sparseEval x (sparseDet M) = (M.map (sparseEval x)).det := by
  induction m with
  | zero => simp [sparseDet,sparseEval]
  | succ m ih =>
    rw [sparseDet,sparseEval_flatten,List.map_ofFn,List.sum_ofFn,Matrix.det_succ_row_zero]
    refine Finset.sum_congr rfl fun j _ => ?_
    have h : sparseEval x [((-1)^j.val,0)] = (-1:Ω)^j.val := by simp [sparseEval]
    simp only [Function.comp_apply,sparseEval_mul,h,ih]
    rfl

def sparseMinors (n : ℕ) (M : Fin t → Fin r → Sparse I) (i : Fin ((t^n)*(r^n))) : Sparse I :=
  let pair := finProdFinEquiv.symm i
  let rows : Fin n → Fin t := finFunctionFinEquiv.symm pair.1
  let cols : Fin n → Fin r := finFunctionFinEquiv.symm pair.2
  sparseDet (Matrix.of fun a b => M (rows a) (cols b))

theorem sparseMinors_spec (n : ℕ) (M : Fin t → Fin r → Sparse I) (x : I → Ω) :
    (∀ i, sparseEval x (sparseMinors n M i) = 0) ↔
      Module.finrank Ω (Submodule.span Ω (Set.range fun i => fun j : Fin 1 × Fin r =>
        sparseEval x (M i j.2))) < n := by
  let v : Fin t → Fin 1 × Fin r → Ω := fun i j => sparseEval x (M i j.2)
  constructor
  · intro h
    by_contra! hn
    obtain ⟨rows,cols,ne⟩ := rank_le_minor v hn
    apply ne
    have z := h (finProdFinEquiv (finFunctionFinEquiv rows,finFunctionFinEquiv cols))
    simp only [sparseMinors,Equiv.symm_apply_apply,sparseDet_spec] at z
    exact z
  · intro h i
    unfold sparseMinors
    dsimp only
    rw [sparseDet_spec]
    by_contra ne
    exact (not_le.mpr h) (minor_rank_le v
      (finFunctionFinEquiv.symm (finProdFinEquiv.symm i).1)
      (finFunctionFinEquiv.symm (finProdFinEquiv.symm i).2) ne)
end Q473Plus.Effect.Atlas.Query

