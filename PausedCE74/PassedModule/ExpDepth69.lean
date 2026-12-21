import ExpMatrixTail50
import ExpToSum65

namespace Q473Plus.Lie.Grid.Model
open NormedSpace
variable {p d : ℕ} [Fact p.Prime] {T : Type*}
    [NormedRing T] [NormedAlgebra ℚ_[p] T] [CompleteSpace T]

theorem exp_term_depth69 {A : Type*} [Ring A] [Algebra ℤ_[p] A]
    (ι : A →+* T) (n : ℕ) (hn : 1 ≤ n) (X : A) (i : ℕ) (hi : 2 ≤ i) :
    ∃ y : A, (i.factorial : ℚ_[p])⁻¹ • (ι ((p : ℤ_[p]) ^ n • X)) ^ i =
      ι ((p : ℤ_[p]) ^ (2*n-1) • y) := by
  obtain ⟨z,hz⟩ := Q473Plus.Lie.factorial_difference (p := p) 1
    ((p : ℤ_[p]) • X) 0 ⟨X,rfl⟩ ⟨0,by simp⟩ ⟨X,by simp⟩ i
  rw [zero_pow (by omega : i ≠ 0), sub_zero] at hz
  have hle : 2*n-1 ≤ (n-1)*i+1 := by
    have h := Nat.mul_le_mul_left (n-1) hi
    omega
  obtain ⟨t,ht⟩ := Nat.exists_eq_add_of_le hle
  refine ⟨(p : ℤ_[p]) ^ t • z, ?_⟩
  have split : (p : ℤ_[p]) ^ n • X =
      (p : ℤ_[p]) ^ (n-1) • ((p : ℤ_[p]) • X) := by
    rw [← mul_smul, ← pow_succ, Nat.sub_add_cancel hn]
  have hp : ((p : ℤ_[p]) ^ n • X) ^ i =
      (i.factorial : ℤ_[p]) • ((p : ℤ_[p]) ^ (2*n-1) • ((p : ℤ_[p]) ^ t • z)) := by
    have hs : (p : ℤ_[p]) ^ ((n-1)*i) * (p : ℤ_[p]) ^ 1 =
        (p : ℤ_[p]) ^ (2*n-1) * (p : ℤ_[p]) ^ t := by
      rw [← pow_add, ht, pow_add _ (2*n-1) t]
    rw [split, smul_pow, ← pow_mul, hz]
    simp only [smul_smul]
    congr 1
    rw [← hs]
    ring
  rw [← map_pow, hp, Nat.cast_smul_eq_nsmul, map_nsmul,
    ← Nat.cast_smul_eq_nsmul ℚ_[p], inv_smul_smul₀]
  exact_mod_cast Nat.factorial_ne_zero i

theorem exp_depth69 (ι : Matrix (Fin d) (Fin d) ℤ_[p] →+* T)
    (cont : Continuous ι) (n : ℕ) (hn : 2 ≤ n) (X : Matrix (Fin d) (Fin d) ℤ_[p]) :
    ∃ y, exp (ι ((p : ℤ_[p]) ^ n • X)) - (1 + ι ((p : ℤ_[p]) ^ n • X)) =
      ι ((p : ℤ_[p]) ^ (2*n-1) • y) := by
  letI : CompactSpace (Matrix (Fin d) (Fin d) ℤ_[p]) :=
    inferInstanceAs (CompactSpace (Fin d → Fin d → ℤ_[p]))
  have hs := Q473Plus.Lie.exp_hasSum65 ι cont (Padic.norm_p_lt_one (p := p))
    ((p : ℤ_[p]) ^ (n-2) • X)
  rw [← mul_smul ((p : ℤ_[p])^2) ((p : ℤ_[p])^(n-2)), ← pow_add,
    show 2 + (n-2) = n by omega] at hs
  have ht := exp_matrix_tail_closed50 ι cont (2*n-1)
    (fun i : ℕ => (i.factorial : ℚ_[p])⁻¹ • (ι ((p : ℤ_[p]) ^ n • X)) ^ i)
    _ hs (exp_term_depth69 ι n (by omega) X)
  simpa using ht

end Q473Plus.Lie.Grid.Model

