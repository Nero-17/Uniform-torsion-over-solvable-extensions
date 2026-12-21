import ExpSummable65

namespace Q473Plus.Lie
open NormedSpace

variable {p : ℕ} [Fact p.Prime] {A T : Type*} [Ring A] [Algebra ℤ_[p] A]
    [TopologicalSpace A] [CompactSpace A]
    [NormedRing T] [NormedAlgebra ℚ_[p] T] [CompleteSpace T]

-- The Cauchy product argument of Mathlib's exp_add_of_commute_of_mem_ball
-- only uses absolute summability of the two input series.
private theorem exp_add_series68 {x y : T} (h : Commute x y)
    (hx : Summable fun i : ℕ => ‖(i.factorial : ℚ_[p])⁻¹ • x ^ i‖)
    (hy : Summable fun i : ℕ => ‖(i.factorial : ℚ_[p])⁻¹ • y ^ i‖) :
    exp (x+y) = exp x * exp y := by
  rw [exp_eq_tsum ℚ_[p], tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm hx hy]
  dsimp only
  conv_lhs =>
    enter [1, _]
    rw [h.add_pow' _, Finset.smul_sum]
  apply tsum_congr
  intro i
  apply Finset.sum_congr rfl
  rintro ⟨j,k⟩ hjk
  change (j,k) ∈ Finset.antidiagonal i at hjk
  have hij : j + k = i := Finset.mem_antidiagonal.mp hjk
  subst i
  rw [← Nat.cast_smul_eq_nsmul ℚ_[p], smul_smul, smul_mul_smul_comm]
  simp only [Nat.cast_add_choose]
  field_simp [Nat.factorial_ne_zero]

theorem exp_norm_summable68 (ι : A →+* T) (cont : Continuous ι)
    (hp : ‖(p : ℚ_[p])‖ < 1) (a : A) :
    Summable (fun i : ℕ => ‖(i.factorial : ℚ_[p])⁻¹ •
      (ι ((p : ℤ_[p]) ^ 2 • a)) ^ i‖) := by
  let b : A := (p : ℤ_[p]) • a
  have xb : ι ((p : ℤ_[p]) ^ 2 • a) = (p : ℚ_[p]) • ι b := by
    rw [pow_two, mul_smul]
    change ι ((p : ℤ_[p]) • b) = _
    rw [Nat.cast_smul_eq_nsmul, map_nsmul, Nat.cast_smul_eq_nsmul]
  obtain ⟨C,hC⟩ := (isCompact_range cont).isBounded.exists_norm_le
  refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) ?_
    ((summable_geometric_of_lt_one (norm_nonneg _) hp).mul_right C)
  intro i
  have repr : ∃ w : A, (i.factorial : ℚ_[p])⁻¹ •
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
  obtain ⟨w,hw⟩ := repr
  rw [hw, norm_smul, norm_pow]
  exact mul_le_mul_of_nonneg_left (hC (ι w) ⟨w,rfl⟩) (by positivity)

theorem exp_nsmul68 (ι : A →+* T) (cont : Continuous ι) (X : A)
    (hX : ∃ a : A, X = (p : ℤ_[p])^2 • a) (n : ℕ) :
    exp (n • ι X) = exp (ι X) ^ n := by
  obtain ⟨a,rfl⟩ := hX
  have hs := exp_norm_summable68 ι cont (Padic.norm_p_lt_one (p := p)) a
  induction n with
  | zero => simp
  | succ n ih =>
    have hn := exp_norm_summable68 ι cont (Padic.norm_p_lt_one (p := p)) (n • a)
    rw [smul_comm ((p : ℤ_[p])^2) n a, map_nsmul] at hn
    rw [succ_nsmul, pow_succ, exp_add_series68 _ hn hs, ih]
    exact (Commute.refl _).smul_left n

theorem exp_power68 (ι : A →+* T) (cont : Continuous ι) (X : A)
    (hX : ∃ a : A, X = (p : ℤ_[p])^2 • a) {U : Subgroup Aˣ} (g : U) (r : ℕ)
    (h0 : exp (ι X) = ι (g ^ (p ^ r)).val.val) (k : ℕ) :
    exp (ι ((p : ℤ_[p]) ^ k • X)) = ι (g ^ (p ^ (k+r))).val.val := by
  have cast : (p : ℤ_[p]) ^ k = ((p ^ k : ℕ) : ℤ_[p]) := by simp
  rw [cast, Nat.cast_smul_eq_nsmul, map_nsmul, exp_nsmul68 ι cont X hX, h0,
    Nat.add_comm k r, pow_add, pow_mul, ← map_pow]
  simp

theorem exp_shift_power68 (ι : A →+* T) (cont : Continuous ι) (X : A)
    {U : Subgroup Aˣ} (g : U) (r : ℕ)
    (h2 : exp (ι ((p : ℤ_[p])^2 • X)) = ι (g ^ (p ^ (2+r))).val.val) (m : ℕ) :
    exp (ι ((p : ℤ_[p]) ^ (m+2) • X)) = ι (g ^ (p ^ (m+2+r))).val.val := by
  rw [pow_add, mul_smul, Nat.add_assoc]
  exact exp_power68 ι cont _ ⟨X,rfl⟩ g (2+r) h2 m

end Q473Plus.Lie


