import Q473Plus.Lie.FactorialDifference

namespace Q473Plus.Lie
variable {p : ℕ} [Fact p.Prime] {A T : Type*} [Ring A] [Algebra ℤ_[p] A]
    [TopologicalSpace A] [CompactSpace A]
    [NormedRing T] [NormedAlgebra ℚ_[p] T] [CompleteSpace T]

theorem exp_summable65 (ι : A →+* T) (cont : Continuous ι)
    (hp : ‖(p : ℚ_[p])‖ < 1) (a : A) :
    Summable (fun i : ℕ => (i.factorial : ℚ_[p])⁻¹ •
      (ι ((p : ℤ_[p]) ^ 2 • a)) ^ i) := by
  let b : A := (p : ℤ_[p]) • a
  have xb : ι ((p : ℤ_[p]) ^ 2 • a) = (p : ℚ_[p]) • ι b := by
    rw [pow_two, mul_smul]
    change ι ((p : ℤ_[p]) • b) = _
    rw [Nat.cast_smul_eq_nsmul, map_nsmul, Nat.cast_smul_eq_nsmul]
  have repr (i : ℕ) : ∃ w : A, (i.factorial : ℚ_[p])⁻¹ •
      (ι ((p : ℤ_[p]) ^ 2 • a)) ^ i = (p : ℚ_[p])^i • ι w := by
    by_cases hi : i = 0
    · subst i
      exact ⟨1, by simp⟩
    obtain ⟨z,hz⟩ := factorial_difference (p := p) 1 b 0
      ⟨a,rfl⟩ ⟨0,by simp⟩ ⟨a,by simp [b]⟩ i
    rw [zero_pow hi, sub_zero] at hz
    refine ⟨(p : ℤ_[p])^1 • z, ?_⟩
    rw [xb, smul_pow, smul_comm, ← map_pow, hz, Nat.cast_smul_eq_nsmul,
      map_nsmul, ← Nat.cast_smul_eq_nsmul ℚ_[p], inv_smul_smul₀]
    exact_mod_cast Nat.factorial_ne_zero i
  obtain ⟨C,hC⟩ := (isCompact_range cont).isBounded.exists_norm_le
  refine Summable.of_norm_bounded
    ((summable_geometric_of_lt_one (norm_nonneg _) hp).mul_right C) ?_
  intro i
  obtain ⟨w,hw⟩ := repr i
  simp only [hw, norm_smul, norm_pow]
  exact mul_le_mul_of_nonneg_left (hC (ι w) ⟨w,rfl⟩) (by positivity)

end Q473Plus.Lie
