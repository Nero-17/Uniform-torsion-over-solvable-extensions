import Mathlib

namespace Q473.CE74

theorem padic_matrix_p_range_closed (p : ℕ) [Fact p.Prime] (ι : Type*) [Fintype ι] :
    IsClosed (Set.range (fun A : Matrix ι ι (PadicInt p) => (p : PadicInt p) • A)) := by
  letI : CompactSpace (Matrix ι ι (PadicInt p)) :=
    inferInstanceAs (CompactSpace (ι → ι → PadicInt p))
  have hc : Continuous (fun A : Matrix ι ι (PadicInt p) => (p : PadicInt p) • A) := by
    apply continuous_matrix
    intro i j
    simp only [Matrix.smul_apply, smul_eq_mul]
    exact continuous_const.mul
      ((continuous_id : Continuous (id : Matrix ι ι (PadicInt p) → _)).matrix_elem i j)
  exact (isCompact_range hc).isClosed

end Q473.CE74
