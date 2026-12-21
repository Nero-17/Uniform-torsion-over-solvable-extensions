import Q473HilbertRowsMatrix
namespace Q473Plus.Effect.Payload.HilbertSingle

variable {K L G : Type} [Field K] [Field L] [Algebra K L] {n d : ℕ} [Fintype G]

theorem chartRows_comp_image473 (p : G ↪ Exp n d) (z : Free p → K)
    (A C : Matrix (Fin n) (Fin n) L) :
    C.mulVec '' (A.mulVec '' chartRowsLocus473 p z) =
      (C * A).mulVec '' chartRowsLocus473 p z := by
  rw [Set.image_image]
  congr 1
  funext x
  simp only [Function.comp_apply, Matrix.mulVec_mulVec]

theorem chartRows_comp_test473 [DecidableEq L] (p : G ↪ Exp n d) (z : Free p → K)
    (A B C D : Matrix (Fin n) (Fin n) L)
    (ab : A * B = 1) (ba : B * A = 1) (cd : C * D = 1) (dc : D * C = 1)
    (y : Fin n → L) :
    y ∈ C.mulVec '' (A.mulVec '' chartRowsLocus473 p z) ∧ y ≠ 0 ↔
      (Finset.univ : Finset G).filter (fun i =>
        (∑ e, algebraMap K L (chartRow p (pad p z) i e) *
          monomial (B.mulVec (D.mulVec y)) e) ≠ 0) = ∅ ∧ B.mulVec (D.mulVec y) ≠ 0 := by
  have left : (C * A) * (B * D) = 1 := by
    rw [mul_assoc, ← mul_assoc A B D, ab, one_mul, cd]
  have right : (B * D) * (C * A) = 1 := by
    rw [mul_assoc, ← mul_assoc D C A, dc, one_mul, ba]
  rw [chartRows_comp_image473, chartRows_matrix_test473 p z _ _ left right]
  simp only [Matrix.mulVec_mulVec]
  apply and_congr_right
  intro _
  constructor
  · intro hy h
    apply hy
    have e := congrArg (C * A).mulVec h
    rw [Matrix.mulVec_mulVec, left, Matrix.one_mulVec, Matrix.mulVec_zero] at e
    exact e
  · intro h hy
    exact h (by rw [hy, Matrix.mulVec_zero])

end Q473Plus.Effect.Payload.HilbertSingle

