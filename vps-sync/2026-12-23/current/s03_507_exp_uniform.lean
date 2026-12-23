import Mathlib

noncomputable section
namespace Q473.ExpUniform507
open Filter Topology

variable {p n : ℕ} [hp : Fact p.Prime]

abbrev Mat (p n : ℕ) [Fact p.Prime] := Matrix (Fin n) (Fin n) ℚ_[p]

def ball (p n : ℕ) [Fact p.Prime] : Set (Mat p n) :=
  {X | ∀ i j, ‖X i j‖ ≤ ((p : ℝ)⁻¹) ^ 2}

private theorem sum_bound (s : Finset (Fin n)) (f : Fin n → ℚ_[p]) (b : ℝ)
    (hb : 0 ≤ b) (h : ∀ i, ‖f i‖ ≤ b) : ‖∑ i ∈ s, f i‖ ≤ b := by
  induction s using Finset.induction_on with
  | empty => simpa using hb
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (Padic.nonarchimedean _ _).trans (max_le (h a) ih)

theorem power_bound {X : Mat p n} (hX : X ∈ ball p n) (k : ℕ) (i j : Fin n) :
    ‖(X ^ k) i j‖ ≤ (((p : ℝ)⁻¹) ^ 2) ^ k := by
  induction k generalizing i j with
  | zero =>
    simp only [pow_zero, Matrix.one_apply]
    split <;> simp
  | succ k ih =>
    rw [pow_succ, Matrix.mul_apply, pow_succ]
    apply sum_bound _ _ _ (by positivity)
    intro l
    rw [norm_mul]
    exact mul_le_mul (ih i l) (hX l j) (norm_nonneg _) (by positivity)

def term (k : ℕ) (X : Mat p n) : Mat p n := (k.factorial : ℚ_[p])⁻¹ • X ^ k

private theorem prime_gt : (1 : ℝ) < p := by exact_mod_cast hp.out.one_lt

theorem term_bound (k : ℕ) (X : Mat p n) (hX : X ∈ ball p n) (i j : Fin n) :
    ‖term k X i j‖ ≤ ((p : ℝ)⁻¹) ^ k := by
  have hp1 : (1 : ℝ) < p := prime_gt
  have hn : (k.factorial : ℚ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr k.factorial_ne_zero
  have hf : ‖(k.factorial : ℚ_[p])⁻¹‖ ≤ (p : ℝ) ^ k := by
    rw [norm_inv, Padic.norm_eq_zpow_neg_valuation hn, Padic.valuation_natCast,
      zpow_neg, inv_inv, zpow_natCast]
    exact pow_le_pow_right₀ hp1.le (multiplicity_factorial_le p k)
  change ‖(k.factorial : ℚ_[p])⁻¹ * (X ^ k) i j‖ ≤ _
  rw [norm_mul]
  refine (mul_le_mul hf (power_bound hX k i j) (norm_nonneg _) (by positivity)).trans ?_
  rw [← mul_pow]
  have he : (p : ℝ) * ((p : ℝ)⁻¹) ^ 2 = (p : ℝ)⁻¹ := by
    rw [sq, ← mul_assoc, mul_inv_cancel₀ (by linarith : (p : ℝ) ≠ 0), one_mul]
  exact le_of_eq (congrArg (fun z : ℝ => z ^ k) he)

private theorem geom : Summable (fun k : ℕ => ((p : ℝ)⁻¹) ^ k) :=
  summable_geometric_of_lt_one (by positivity) (inv_lt_one_of_one_lt₀ prime_gt)

theorem exp_entry {X : Mat p n} (hX : X ∈ ball p n) (i j : Fin n) :
    (∑' k, term k X i j) = NormedSpace.exp X i j := by
  let M : Mat p n := Matrix.of fun a b => ∑' k, term k X a b
  have hs : HasSum (fun k => term k X) M := by
    change Tendsto (fun s : Finset ℕ => ∑ k ∈ s, term k X) atTop (𝓝 M)
    apply tendsto_pi_nhds.mpr
    intro a
    apply tendsto_pi_nhds.mpr
    intro b
    simp only [Matrix.sum_apply]
    exact (Summable.of_norm_bounded (f := fun k => term k X a b) (geom (p := p)) (fun k => term_bound k X hX a b)).hasSum
  rw [NormedSpace.exp_eq_tsum ℚ_[p]]
  change M i j = (∑' k, term k X) i j
  rw [hs.tsum_eq]

theorem uniform (i j : Fin n) :
    TendstoUniformlyOn (fun N (X : Mat p n) => ∑ k ∈ Finset.range N, term k X i j)
      (fun X => NormedSpace.exp X i j) atTop (ball p n) := by
  refine (tendstoUniformlyOn_tsum_nat (f := fun k (X : Mat p n) => term k X i j)
    (s := ball p n) (geom (p := p)) (fun k X hX => term_bound k X hX i j)).congr_right ?_
  exact fun _ hX => exp_entry hX i j

theorem continuous_exp : ContinuousOn (NormedSpace.exp : Mat p n → Mat p n) (ball p n) := by
  apply continuousOn_pi.mpr
  intro i
  apply continuousOn_pi.mpr
  intro j
  apply (uniform (p := p) i j).continuousOn
  apply Eventually.frequently
  filter_upwards with N
  apply Continuous.continuousOn
  apply continuous_finsetSum
  intro k _
  change Continuous (fun X : Mat p n => (k.factorial : ℚ_[p])⁻¹ * (X ^ k) i j)
  have hpow : Continuous (fun X : Mat p n => X ^ k) := continuous_pow k
  exact continuous_const.mul (hpow.matrix_elem i j)

end Q473.ExpUniform507
