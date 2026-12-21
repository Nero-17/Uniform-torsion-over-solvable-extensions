import Q473HilbertRowsCone
namespace Q473Plus.Effect.Payload.HilbertSingle

variable {K L G : Type} [Field K] [Field L] [Algebra K L] {n d : ℕ} [Fintype G]

def chartRowsLocus473 (p : G ↪ Exp n d) (z : Free p → K) : Set (Fin n → L) :=
  {x | Ideal.map (MvPolynomial.map (MvPolynomial.eval₂Hom (Int.castRingHom K) z))
    (rowIdeal (universalRows p)) ≤ RingHom.ker (MvPolynomial.aeval (R := K) x).toRingHom}

theorem chartRows_matrix_iff473 (p : G ↪ Exp n d) (z : Free p → K)
    (A B : Matrix (Fin n) (Fin n) L) (ab : A * B = 1) (ba : B * A = 1)
    (y : Fin n → L) :
    y ∈ A.mulVec '' chartRowsLocus473 p z ↔ B.mulVec y ∈ chartRowsLocus473 p z := by
  constructor
  · rintro ⟨x,hx,rfl⟩
    rwa [Matrix.mulVec_mulVec, ba, Matrix.one_mulVec]
  · intro hy
    exact ⟨B.mulVec y, hy, by rw [Matrix.mulVec_mulVec, ab, Matrix.one_mulVec]⟩

theorem chartRows_matrix_test473 [DecidableEq L] (p : G ↪ Exp n d) (z : Free p → K)
    (A B : Matrix (Fin n) (Fin n) L) (ab : A * B = 1) (ba : B * A = 1)
    (y : Fin n → L) :
    y ∈ A.mulVec '' chartRowsLocus473 p z ↔
      (Finset.univ : Finset G).filter (fun i =>
        (∑ e, algebraMap K L (chartRow p (pad p z) i e) * monomial (B.mulVec y) e) ≠ 0) = ∅ := by
  rw [chartRows_matrix_iff473 p z A B ab ba]
  exact chartRows_eval_all473 p z (B.mulVec y)

theorem chartRows_matrix_cone473 (p : G ↪ Exp n d) (z : Free p → K)
    (A : Matrix (Fin n) (Fin n) L) (c : L) (y : Fin n → L)
    (hy : y ∈ A.mulVec '' chartRowsLocus473 p z) :
    c • y ∈ A.mulVec '' chartRowsLocus473 p z := by
  obtain ⟨x,hx,rfl⟩ := hy
  refine ⟨c • x, chartRows_cone473 p z x c hx, ?_⟩
  rw [Matrix.mulVec_smul]

end Q473Plus.Effect.Payload.HilbertSingle
