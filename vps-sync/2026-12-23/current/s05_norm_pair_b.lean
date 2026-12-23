import Mathlib

namespace Q473.CE74.Norm1312
variable {ι : Type*} [Fintype ι]

noncomputable def energy (A : Matrix ι ι ℝ) : ℝ :=
  ∑ i, ∑ j, A i j ^ 2

theorem energy_mul (A B : Matrix ι ι ℝ) :
    energy (A * B) ≤ energy A * energy B := by
  calc
    energy (A * B) ≤ ∑ i, ∑ j, (∑ k, A i k ^ 2) * (∑ k, B k j ^ 2) := by
      unfold energy
      apply Finset.sum_le_sum
      intro i _
      apply Finset.sum_le_sum
      intro j _
      rw [Matrix.mul_apply]
      exact Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun k => A i k) (fun k => B k j)
    _ = energy A * energy B := by
      simp only [← Finset.mul_sum, ← Finset.sum_mul]
      unfold energy
      congr 1
      exact Finset.sum_comm

/-- The ordered orthogonal sum has four rows and four columns of blocks. -/
theorem energy_blocks (M : Matrix (Fin 4 × ι) (Fin 4 × ι) ℝ) :
    energy M = ∑ a : Fin 4, ∑ b : Fin 4,
      energy (M.submatrix (fun i : ι => (a,i)) (fun j : ι => (b,j))) := by
  simp only [energy, Fintype.sum_prod_type, Matrix.submatrix_apply]
  apply Finset.sum_congr rfl
  intro a _
  exact Finset.sum_comm

theorem energy_directSum (A : Fin 4 → Matrix ι ι ℝ) :
    energy (Matrix.of fun i j : Fin 4 × ι =>
      if i.1 = j.1 then A i.1 i.2 j.2 else (0 : ℝ)) = ∑ a, energy (A a) := by
  simp [energy, Fintype.sum_prod_type]

#print axioms energy_mul
#print axioms energy_blocks
#print axioms energy_directSum
end Q473.CE74.Norm1312
