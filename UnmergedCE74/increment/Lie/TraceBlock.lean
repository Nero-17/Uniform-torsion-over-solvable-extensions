import Q473Plus.Effect.Tensor

namespace Q473Plus.Effect.Swap

variable {N I : Type} [Fintype N] [Fintype I] [DecidableEq I]

/-- The dual of the unit indexed by (i,j) is the transposed unit divided
by the multiplicity. Only the term (b,a) survives on this tensor. -/
theorem trace_block_exchange_ce74 (e : I → I → Matrix N N ℂ)
    (mul : ∀ i j k l, e i j * e k l = if j = k then e i l else 0)
    (m : ℕ) (a b c d : I) :
    (∑ i, ∑ j, pairMatrix (e i j) ((m : ℂ)⁻¹ • e j i)) *
      pairMatrix (e a c) (e b d) =
      (m : ℂ)⁻¹ • pairMatrix (e b c) (e a d) := by
  simp only [Finset.sum_mul, pairMatrix_mul, Matrix.smul_mul, mul]
  rw [Finset.sum_eq_single b]
  · rw [Finset.sum_eq_single a]
    · ext ⟨u,v⟩ ⟨x,y⟩
      simp [pairMatrix]
      <;> ring
    · intro j _ hj
      ext ⟨u,v⟩ ⟨x,y⟩
      simp [pairMatrix, hj]
    · simp
  · intro i _ hi
    apply Finset.sum_eq_zero
    intro j _
    ext ⟨u,v⟩ ⟨x,y⟩
    simp [pairMatrix, hi]
  · simp

theorem trace_block_witness_ce74 (e : I → I → Matrix N N ℂ)
    (mul : ∀ i j k l, e i j * e k l = if j = k then e i l else 0)
    (m : ℕ) (a b : I) :
    let S := ∑ i, ∑ j, pairMatrix (e i j) ((m : ℂ)⁻¹ • e j i)
    let W := pairMatrix (e a a) (e b b)
    ∃ U : Matrix (N × N) (N × N) ℂ,
      S * W = (m : ℂ)⁻¹ • U ∧ S * U = (m : ℂ)⁻¹ • W :=
  ⟨pairMatrix (e b a) (e a b), trace_block_exchange_ce74 e mul m a b a b,
    trace_block_exchange_ce74 e mul m b a a b⟩

end Q473Plus.Effect.Swap
