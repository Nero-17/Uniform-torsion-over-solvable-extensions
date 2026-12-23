import Mathlib.LinearAlgebra.Matrix.Rank

namespace Q473.S06_17150

open Matrix

private theorem rank_units {k n : Type*} [Field k] [Fintype n] [DecidableEq n]
    (V M U : Matrix n n k) (hV : IsUnit V) (hU : IsUnit U) :
    (V * M * U).rank = M.rank := by
  rw [rank_mul_eq_left_of_isUnit_det U (V * M) ((isUnit_iff_isUnit_det U).mp hU),
      rank_mul_eq_right_of_isUnit_det V M ((isUnit_iff_isUnit_det V).mp hV)]

/-- The scalar extension step of the rank lemma applies to every endomorphism
matrix, independently of the geometric hypotheses on the variety. -/
theorem rank_extension {k K n : Type*} [Field k] [Field K] [Fintype n]
    (f : k →+* K) (M : Matrix n n k) : (M.map f).rank = M.rank := by
  classical
  obtain ⟨V, U, e, hV, hU, h⟩ := M.exists_rank_normal_form
  rw [← diagonal_one, ← diagonal_zero, fromBlocks_diagonal, submatrix_diagonal_equiv] at h
  let F : Matrix n n k →+* Matrix n n K := f.mapMatrix
  change (F M).rank = M.rank
  rw [← rank_units (F V) (F M) (F U) (hV.map F) (hU.map F),
      ← map_mul, ← map_mul, ← rank_units V M U hV hU, h]
  simp only [F, RingHom.mapMatrix_apply, diagonal_map (map_zero f), rank_diagonal,
    map_ne_zero_iff f f.injective]

end Q473.S06_17150
