import WeightedBetti11
namespace Q473Plus.Lie.Primes
open Matrix
variable {n : ℕ} {d : Fin n → ℕ} {N : Type} [Fintype N] [DecidableEq N]

theorem weighted_gram12
    (ρ : (∀ i, Matrix (Fin (d i)) (Fin (d i)) ℂ) →ₐ[ℂ] Matrix N N ℂ)
    (m : Fin n → ℕ) (hm : ∀ i, 0 < m i)
    (P : Matrix N (Σ i, Fin (m i) × Fin (d i)) ℂ)
    (Q : Matrix (Σ i, Fin (m i) × Fin (d i)) N ℂ)
    (hPQ : P * Q = 1) (hQP : Q * P = 1)
    (act : ∀ (x : ∀ i, Matrix (Fin (d i)) (Fin (d i)) ℂ)
      (j : Fin n) (r : Fin (m j)) (k : Fin (d j)) (a : N),
      (ρ x * P) a ⟨j,r,k⟩ = ∑ l, P a ⟨j,r,l⟩ * x j l k)
    (U V : Matrix N N ℂ) (inv : V * U = 1)
    {ι : Type} [Fintype ι] [DecidableEq ι]
    (b : Module.Basis ι ℂ (∀ i, Matrix (Fin (d i)) (Fin (d i)) ℂ)) :
    let G : Matrix ι ι ℂ := Matrix.of fun i j =>
      ((U * ρ (b i) * V) * (U * ρ (b j) * V)).trace
    (∀ c : ι → ℂ, G *ᵥ c = 0 → c = 0) ∧ G.det ≠ 0 := by
  classical
  intro G
  obtain ⟨_, nd, _⟩ := weighted_betti11 ρ m hm P Q hPQ hQP act U V inv
  have ker : ∀ c : ι → ℂ, G *ᵥ c = 0 → c = 0 := by
    intro c hc
    let z := ∑ j, c j • b j
    have test (i : ι) : ((U * ρ z * V) * (U * ρ (b i) * V)).trace = 0 := by
      rw [Matrix.trace_mul_comm]
      have hi := congrFun hc i
      change (∑ j, G i j * c j) = 0 at hi
      unfold z
      rw [map_sum]
      simp only [map_smul, Finset.mul_sum, Finset.sum_mul, Matrix.mul_smul,
        Matrix.smul_mul, Matrix.trace_sum, Matrix.trace_smul, smul_eq_mul]
      refine Eq.trans (Finset.sum_congr rfl ?_) hi
      intro j _
      exact mul_comm _ _
    have hz : z = 0 := by
      apply nd
      intro y
      have expand : ρ y = ∑ i, (b.repr y) i • ρ (b i) := by
        simpa only [map_sum, map_smul] using (congrArg ρ (b.sum_repr y)).symm
      rw [expand]
      simp only [map_smul, Finset.mul_sum, Finset.sum_mul, Matrix.mul_smul,
        Matrix.smul_mul, Matrix.trace_sum, Matrix.trace_smul, smul_eq_mul, test,
        mul_zero, Finset.sum_const_zero]
    funext i
    exact (Fintype.linearIndependent_iff.mp b.linearIndependent) c hz i
  refine ⟨ker, ?_⟩
  intro h
  obtain ⟨c, hc, hker⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr h
  exact hc (ker c hker)

end Q473Plus.Lie.Primes

