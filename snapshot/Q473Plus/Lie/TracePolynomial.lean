import Q473Plus.Lie.TraceSandwich

namespace Q473Plus.Effect.Swap
open Q473Plus.Lie.Primes Matrix

variable {N : Type} [Fintype N] [DecidableEq N]

theorem annihilate_right (S W : Matrix N N ℂ) (n : ℕ)
    (hit : S * W = 0 ∨ ∃ m : ℕ, 2 ≤ m ∧ m ≤ n ∧
      S * (S * W) = ((m : ℂ)⁻¹ * (m : ℂ)⁻¹) • W) :
    swapPoly S n * W = 0 := by
  apply Matrix.ext_of_mulVec_single
  intro j
  rw [← Matrix.mulVec_mulVec,Matrix.zero_mulVec]
  rcases hit with ho | ⟨m,hm,hn,eq⟩
  · have hz : S.mulVec (W.mulVec (Pi.single j 1)) = 0 := by
      rw [Matrix.mulVec_mulVec,ho, Matrix.zero_mulVec]
    exact annihilate_block S _ 0 (by rw [hz, Matrix.mulVec_zero,zero_smul]) n (.inl hz)
  · refine annihilate_block S _ ((m : ℂ)⁻¹ * (m : ℂ)⁻¹) ?_ n (.inr ⟨m,hm,hn,?_⟩)
    · rw [Matrix.mulVec_mulVec,Matrix.mulVec_mulVec,Matrix.mul_assoc,eq,Matrix.smul_mulVec]
    · have hnz : (m : ℂ) ≠ 0 := by exact_mod_cast (show m ≠ 0 by omega)
      field_simp

theorem annihilate_same (S : Matrix (N × N) (N × N) ℂ) (A B X Y : Matrix N N ℂ)
    (m n : ℕ) (hm : 2 ≤ m) (hn : m ≤ n)
    (hby : B * Y = Y) (hax : A * X = X) (hxy : X * Y = A) (hyx : Y * X = B)
    (h1 : S * pairMatrix A B = (m : ℂ)⁻¹ • pairMatrix Y X)
    (h2 : S * pairMatrix B A = (m : ℂ)⁻¹ • pairMatrix X Y) :
    swapPoly S n * pairMatrix A B = 0 := by
  refine annihilate_right S _ n (.inr ⟨m,hm,hn,?_⟩)
  have eq : S * pairMatrix Y X = (m : ℂ)⁻¹ • pairMatrix A B := by
    calc
      _ = S * pairMatrix B A * pairMatrix Y X := by
        rw [Matrix.mul_assoc,pairMatrix_mul,hby,hax]
      _ = _ := by rw [h2,smul_mul_assoc,pairMatrix_mul,hxy,hyx]
  rw [h1,mul_smul_comm,eq,smul_smul]

theorem annihilate_sum {n : ℕ} {d : Fin n → ℕ}
    (W : Matrix (N × N) (N × N) ℂ) (A : ∀ i, Fin (d i) → Matrix N N ℂ)
    (hs : ∑ i, ∑ a, A i a = 1)
    (hz : ∀ i j a b, W * pairMatrix (A i a) (A j b) = 0) : W = 0 := by
  have id : (1 : Matrix (N × N) (N × N) ℂ) =
      ∑ i, ∑ a, ∑ j, ∑ b, pairMatrix (A i a) (A j b) := by
    have eq : pairMatrix (1 : Matrix N N ℂ) 1 = 1 := by
      simpa only [pairMatrix_mul,one_mul] using pairMatrix_inv (1 : Matrix N N ℂ) 1 (one_mul _)
    rw [← eq,← hs]
    ext ⟨u,v⟩ ⟨x,y⟩
    simp only [pairMatrix,Matrix.of_apply,Matrix.sum_apply,Finset.sum_mul]
    simp only [Finset.mul_sum]
  calc
    W = W * 1 := (mul_one _).symm
    _ = 0 := by rw [id]; simp only [Finset.mul_sum,hz,Finset.sum_const_zero]

end Q473Plus.Effect.Swap
