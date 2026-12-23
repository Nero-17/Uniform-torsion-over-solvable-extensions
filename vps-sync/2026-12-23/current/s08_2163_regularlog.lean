import Mathlib

noncomputable section
namespace Q473.Log2163.Regular
open scoped Matrix.Norms.Elementwise

variable {p : ℕ} [hp : Fact p.Prime] {ι : Type*} [Fintype ι] [DecidableEq ι]

private theorem denominator (n : ℕ) (hn : 0 < n) :
    ‖(n : ℚ_[p])⁻¹‖ ≤ (n : ℝ) := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases hd : p ∣ n
    · obtain ⟨m, rfl⟩ := hd
      have hm : 0 < m := by
        by_contra! h
        have : m = 0 := by omega
        simp [this] at hn
      have hlt : m < p * m := by
        simpa using Nat.mul_lt_mul_of_pos_right hp.out.one_lt hm
      rw [Nat.cast_mul, Nat.cast_mul, norm_inv, norm_mul, Padic.norm_p,
        mul_inv_rev, inv_inv, ← norm_inv, mul_comm ‖(m : ℚ_[p])⁻¹‖]
      exact mul_le_mul_of_nonneg_left (ih m hlt hm) (by positivity)
    · rw [norm_inv, Padic.norm_natCast_eq_one_iff.mpr (hp.out.coprime_iff_not_dvd.mpr hd),
        inv_one]
      exact_mod_cast (show 1 ≤ n from hn)

private theorem ultra (f : ι → ℚ_[p]) (r : ℝ) (hr : 0 ≤ r)
    (hf : ∀ i, ‖f i‖ ≤ r) (s : Finset ι) : ‖∑ i ∈ s, f i‖ ≤ r := by
  induction s using Finset.induction_on with
  | empty => simpa using hr
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (Padic.nonarchimedean _ _).trans (max_le (hf a) ih)

private theorem power_bound (a : Matrix ι ι ℚ_[p])
    (ha : ∀ i j, ‖a i j‖ ≤ ‖(p : ℚ_[p])‖ ^ 2) (n : ℕ) :
    ∀ i j, ‖(a ^ n) i j‖ ≤ (1 / 4 : ℝ) ^ n := by
  have hq : ‖(p : ℚ_[p])‖ ≤ (1 / 2 : ℝ) := by
    rw [Padic.norm_p, one_div]
    exact inv_anti₀ (by norm_num : (0 : ℝ) < 2)
      (show (2 : ℝ) ≤ p by exact_mod_cast hp.out.two_le)
  have h : ∀ i j, ‖a i j‖ ≤ (1 / 4 : ℝ) := by
    intro i j
    exact (ha i j).trans ((pow_le_pow_left₀ (norm_nonneg _) hq 2).trans (by norm_num))
  induction n with
  | zero =>
    intro i j
    by_cases hij : i = j <;> simp [Matrix.one_apply, hij]
  | succ n ih =>
    intro i j
    rw [pow_succ, Matrix.mul_apply, pow_succ]
    apply ultra _ _ (by positivity)
    intro k
    rw [norm_mul]
    exact mul_le_mul (ih i k) (h k j) (norm_nonneg _) (by positivity)

def coefficient (p : ℕ) [Fact p.Prime] (n : ℕ) : ℚ_[p] :=
  (-1 : ℚ_[p]) ^ n * ((n + 1 : ℕ) : ℚ_[p])⁻¹

def term (x : Matrix ι ι ℚ_[p]) (n : ℕ) :=
  coefficient p n • ((x - 1) ^ (n + 1))

noncomputable def mercator (x : Matrix ι ι ℚ_[p]) := ∑' n, term x n

theorem converges (x : Matrix ι ι ℚ_[p])
    (hx : ∀ i j, ‖(x - 1) i j‖ ≤ ‖(p : ℚ_[p])‖ ^ 2) :
    HasSum (term x) (mercator x) := by
  apply Summable.hasSum
  change Summable (fun n => fun i j => term x n i j)
  refine Pi.summable.mpr fun i => Pi.summable.mpr fun j => ?_
  apply Summable.of_norm_bounded (summable_geometric_of_lt_one
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num))
  intro n
  have hc : ‖coefficient p n‖ ≤ (2 : ℝ) ^ n := by
    rw [coefficient, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul]
    refine (denominator (p := p) (n+1) (by omega)).trans ?_
    have h : n + 1 ≤ 2 ^ n := by
      induction n with
      | zero => simp
      | succ k ih => rw [pow_succ]; omega
    exact_mod_cast h
  rw [term, Matrix.smul_apply, smul_eq_mul, norm_mul]
  refine (mul_le_mul hc (power_bound _ hx (n+1) i j) (norm_nonneg _) (by positivity)).trans ?_
  rw [pow_succ, ← mul_assoc, ← mul_pow]
  rw [show (2 : ℝ) * (1 / 4) = 1 / 2 by norm_num]
  exact mul_le_of_le_one_right (by positivity) (by norm_num)

abbrev Mat (p : ℕ) [Fact p.Prime] (ι : Type*) := Matrix ι ι ℚ_[p]

def opTerm (F : Mat p ι → Mat p ι) (y : Mat p ι) (n : ℕ) :=
  coefficient p n • ((fun z => F z - z)^[n+1] y)

noncomputable def opLog (F : Mat p ι → Mat p ι) (y : Mat p ι) :=
  ∑' n, opTerm F y n

theorem left_power (x y : Mat p ι) (n : ℕ) :
    (fun z => x * z - z)^[n] y = (x - 1) ^ n * y := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih, pow_succ', mul_assoc, sub_mul, one_mul]

theorem right_power (x y : Mat p ι) (n : ℕ) :
    (fun z => z * x - z)^[n] y = y * (x - 1) ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih, pow_succ, ← mul_assoc, mul_sub, mul_one]

theorem regular_hasSum (x y : Mat p ι)
    (hx : ∀ i j, ‖(x - 1) i j‖ ≤ ‖(p : ℚ_[p])‖ ^ 2) :
    HasSum (opTerm (fun z => x * z) y) (mercator x * y) ∧
    HasSum (opTerm (fun z => z * x) y) (y * mercator x) := by
  constructor
  · have h : opTerm (fun z => x * z) y = fun n => term x n * y := by
      funext n
      simp only [opTerm, left_power, term, smul_mul_assoc]
    rw [h]
    exact (converges x hx).mul_right y
  · have h : opTerm (fun z => z * x) y = fun n => y * term x n := by
      funext n
      simp only [opTerm, right_power, term, mul_smul_comm]
    rw [h]
    exact (converges x hx).mul_left y

theorem regular_log (x y : Mat p ι)
    (hx : ∀ i j, ‖(x - 1) i j‖ ≤ ‖(p : ℚ_[p])‖ ^ 2) :
    opLog (fun z => x * z) y = mercator x * y ∧
    opLog (fun z => z * x) y = y * mercator x :=
  ⟨(regular_hasSum x y hx).1.tsum_eq, (regular_hasSum x y hx).2.tsum_eq⟩

end Q473.Log2163.Regular
