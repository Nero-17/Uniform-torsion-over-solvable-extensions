import ExpMatrixTail50
import Q473Plus.Lie.ExpDifference

namespace Q473Plus.Lie.Grid.Model
open NormedSpace
variable {p d : ℕ} [Fact p.Prime] {T : Type*}
    [NormedRing T] [NormedAlgebra ℚ_[p] T] [CompleteSpace T]

theorem exp_matrix_remainder50
    (ι : Matrix (Fin d) (Fin d) ℤ_[p] →+* T) (cont : Continuous ι)
    (m : ℕ) (X : Matrix (Fin d) (Fin d) ℤ_[p])
    (small : ι ((p : ℤ_[p]) ^ (m+2) • X) ∈
      Metric.eball (0 : T) (expSeries ℚ_[p] T).radius) :
    ∃ y, exp (ι ((p : ℤ_[p]) ^ (m+2) • X)) -
      (1 + ι ((p : ℤ_[p]) ^ (m+2) • X)) = ι ((p : ℤ_[p]) ^ (m+2+m) • y) := by
  have hs := expSeries_hasSum_exp_of_mem_ball' (ι ((p : ℤ_[p]) ^ (m+2) • X)) small
  have ht := exp_matrix_tail_closed50 ι cont (m+2+m)
    (fun i : ℕ => (i.factorial : ℚ_[p])⁻¹ • (ι ((p : ℤ_[p]) ^ (m+2) • X)) ^ i)
    _ hs
  suffices hd : ∀ i : ℕ, 2 ≤ i → ∃ y,
      (i.factorial : ℚ_[p])⁻¹ • (ι ((p : ℤ_[p]) ^ (m+2) • X)) ^ i =
        ι ((p : ℤ_[p]) ^ (m+2+m) • y) by
    simpa using ht hd
  intro i hi
  obtain ⟨z, hz⟩ := Q473Plus.Lie.factorial_difference (p := p) 1
    ((p : ℤ_[p]) • X) 0 ⟨X, rfl⟩ ⟨0, by simp⟩ ⟨X, by simp⟩ i
  rw [zero_pow (by omega : i ≠ 0), sub_zero] at hz
  have hle : m+2+m ≤ (m+1)*i := by
    have h := Nat.mul_le_mul_left (m+1) hi
    omega
  obtain ⟨t, ht'⟩ := Nat.exists_eq_add_of_le hle
  refine ⟨(p : ℤ_[p]) ^ t • ((p : ℤ_[p]) ^ 1 • z), ?_⟩
  have hp : ((p : ℤ_[p]) ^ (m+2) • X) ^ i =
      (i.factorial : ℤ_[p]) • ((p : ℤ_[p]) ^ (m+2+m) •
        ((p : ℤ_[p]) ^ t • ((p : ℤ_[p]) ^ 1 • z))) := by
    rw [pow_succ (p : ℤ_[p]) (m+1), mul_smul, smul_pow, ← pow_mul, hz,
      ht', pow_add _ (m+2+m) t, mul_smul]
    all_goals
      simp only [smul_smul]
      congr 1
      ring
  rw [← map_pow, hp, Nat.cast_smul_eq_nsmul, map_nsmul,
    ← Nat.cast_smul_eq_nsmul ℚ_[p], inv_smul_smul₀]
  exact_mod_cast Nat.factorial_ne_zero i

end Q473Plus.Lie.Grid.Model
