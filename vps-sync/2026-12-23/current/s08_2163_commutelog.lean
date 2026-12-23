import Mathlib

namespace Q473.CommuteLog2163
open Filter Topology Finset
variable {p : ℕ} [Fact p.Prime] {ι : Type*} [Fintype ι] [DecidableEq ι]
local notation "K" => ℚ_[p]
local notation "M" => Matrix ι ι K

private theorem bin (n k : ℕ) :
    ((n+1).choose (k+1) : K) * (k+1 : K) = (n+1 : K) * n.choose k := by
  induction n generalizing k with
  | zero =>
    cases k with
    | zero => simp
    | succ k => rw [Nat.choose_eq_zero_of_lt (by omega : 1 < k+1+1),
        Nat.choose_eq_zero_of_lt (by omega : 0 < k+1)]; simp
  | succ n ih =>
    cases k with
    | zero => simp
    | succ k =>
      rw [Nat.choose_succ_succ (n+1) (k+1), Nat.cast_add]
      have h := ih (k+1)
      have g := ih k
      have d : ((n+1).choose (k+1) : K) = (n.choose k : K) + n.choose (k+1) := by
        rw [Nat.choose_succ_succ, Nat.cast_add]
      push_cast at *
      linear_combination h + g - ((n : K)+1) * d

private theorem coeff (k : ℕ) :
    Tendsto (fun n : ℕ => ((p^n-1).choose k : K)) atTop (𝓝 ((-1 : K)^k)) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have ht : Tendsto (fun n : ℕ => (p : K)^n) atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_norm_lt_one Padic.norm_p_lt_one
    have hn : (k : K) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero k
    have l := ((ht.mul ih).div_const ((k : K)+1)).sub ih
    simp only [zero_mul, zero_div, zero_sub] at l
    rw [pow_succ, mul_neg_one]
    apply l.congr'
    filter_upwards with n
    have h := bin (p := p) (p^n-1) k
    have e : p^n-1+1 = p^n := Nat.sub_add_cancel (pow_pos (Fact.out : p.Prime).pos n)
    have ce := congrArg (fun a : ℕ => (a : K)) e
    change ((p^n-1+1 : ℕ) : K) = ((p^n : ℕ) : K) at ce
    rw [Nat.cast_add, Nat.cast_one, Nat.cast_pow] at ce
    rw [e, ce] at h
    have d := Nat.choose_succ_succ (p^n-1) k
    rw [Nat.succ_eq_add_one, Nat.succ_eq_add_one, e] at d
    rw [← h, mul_div_cancel_right₀ _ hn, d, Nat.cast_add]
    ring

private theorem nbound (n : ℕ) : ‖(n : K)‖ ≤ 1 := by
  rw [← PadicInt.coe_natCast]
  exact (n : ℤ_[p]).property

private theorem ibound (k : ℕ) : ‖((k+1 : ℕ) : K)⁻¹‖ ≤ (p : ℝ)^(k+1) := by
  have hp : (1 : ℝ) ≤ p := by exact_mod_cast (Fact.out : p.Prime).pos
  have h : ‖(((k+1).factorial : ℕ) : K)⁻¹‖ ≤ (p : ℝ)^(k+1) := by
    rw [norm_inv, Padic.norm_eq_zpow_neg_valuation (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)),
      Padic.valuation_natCast, zpow_neg, zpow_natCast, inv_inv]
    exact pow_le_pow_right₀ hp (multiplicity_factorial_le p (k+1))
  have eq : ((k+1 : ℕ) : K)⁻¹ =
      (k.factorial : K) * (((k+1).factorial : ℕ) : K)⁻¹ := by
    rw [Nat.factorial_succ, Nat.cast_mul, mul_inv_rev, ← mul_assoc,
      mul_inv_cancel₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)), one_mul]
  rw [eq, norm_mul]
  exact (mul_le_of_le_one_left (norm_nonneg _) (nbound (p := p) _)).trans h

private def small (X : M) : Prop := ∀ i j, ‖X i j‖ ≤ ((p : ℝ)⁻¹)^2

private theorem mulB (X Y : M) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hx : ∀ i j, ‖X i j‖ ≤ a) (hy : ∀ i j, ‖Y i j‖ ≤ b) (i j : ι) :
    ‖(X*Y) i j‖ ≤ a*b := by
  rw [Matrix.mul_apply]
  suffices ∀ s : Finset ι, ‖∑ k ∈ s, X i k * Y k j‖ ≤ a*b from this _
  intro s
  induction s using Finset.induction_on with
  | empty => simpa using mul_nonneg ha hb
  | @insert k s h ih =>
    rw [sum_insert h]
    apply (IsUltrametricDist.norm_add_le_max _ _).trans
    rw [norm_mul]
    exact max_le (mul_le_mul (hx i k) (hy k j) (norm_nonneg _) ha) ih

private theorem powB {X : M} (hx : small X) (k : ℕ) (i j : ι) :
    ‖(X^(k+1)) i j‖ ≤ ((p : ℝ)⁻¹ ^ 2)^(k+1) := by
  induction k generalizing i j with
  | zero => simpa using hx i j
  | succ k ih =>
    rw [pow_succ _ (k+1), pow_succ _ (k+1)]
    exact mulB _ _ (a := ((p : ℝ)⁻¹ ^ 2)^(k+1)) (b := (p : ℝ)⁻¹ ^ 2) (by positivity) (by positivity) ih hx i j

noncomputable def mercator (A : M) : M := Matrix.of fun i j =>
  ∑' k : ℕ, (-1 : K)^k * ((k+1 : ℕ) : K)⁻¹ * ((A-1)^(k+1)) i j

private noncomputable def slope (A : M) (n : ℕ) : M :=
  ((p : K)^n)⁻¹ • (A^(p^n) - 1)

private theorem expansion (X : M) (m : ℕ) :
    ((m+1 : ℕ) : K)⁻¹ • ((1+X)^(m+1) - 1) =
      ∑ k ∈ range (m+1), ((m.choose k : K) * ((k+1 : ℕ) : K)⁻¹) • X^(k+1) := by
  rw [add_comm (1 : M) X, (Commute.one_right X).add_pow, sum_range_succ']
  simp only [one_pow, pow_zero, mul_one, Nat.choose_zero_right, Nat.cast_one,
    add_sub_cancel_right, Finset.smul_sum]
  apply sum_congr rfl
  intro k _
  have e : (((m+1).choose (k+1) : ℕ) : M) =
      (((m+1).choose (k+1) : ℕ) : K) • (1 : M) := by
    rw [← Algebra.algebraMap_eq_smul_one, map_natCast]
  rw [e, mul_smul_comm, mul_one, smul_smul]
  congr 1
  have h := bin (p := p) m k
  have hn : (m : K)+1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero m
  have hk : (k : K)+1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero k
  push_cast
  field_simp
  exact h

private theorem lim (A : M) (ha : small (A-1)) (i j : ι) :
    Tendsto (fun n => slope A n i j) atTop (𝓝 (mercator A i j)) := by
  let X := A-1
  let f : ℕ → ℕ → K := fun n k =>
    ((p^n-1).choose k : K) * ((k+1 : ℕ) : K)⁻¹ * (X^(k+1)) i j
  have hp : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  have l : Tendsto (fun n => ∑' k, f n k) atTop (𝓝 (mercator A i j)) := by
    unfold mercator
    rw [Matrix.of_apply]
    have hs : Summable (fun k : ℕ => (p : ℝ)⁻¹ ^ (k+1)) := by
      simp_rw [pow_succ]
      exact (summable_geometric_of_lt_one (by positivity) (inv_lt_one_of_one_lt₀ hp)).mul_right (p : ℝ)⁻¹
    apply tendsto_tsum_of_dominated_convergence hs
    · intro k
      exact ((coeff (p := p) k).mul_const _).mul_const _
    · filter_upwards with n k
      unfold f
      rw [norm_mul, norm_mul]
      refine (mul_le_mul ((mul_le_of_le_one_left (norm_nonneg _) (nbound (p := p) _)).trans
        (ibound (p := p) k)) (powB ha k i j) (norm_nonneg _) (by positivity)).trans ?_
      rw [← mul_pow, sq, ← mul_assoc, mul_inv_cancel₀ (by linarith : (p : ℝ) ≠ 0), one_mul]
  apply l.congr'
  filter_upwards with n
  have e : p^n-1+1 = p^n := Nat.sub_add_cancel (pow_pos (Fact.out : p.Prime).pos n)
  have d := expansion X (p^n-1)
  rw [e, Nat.cast_pow, show 1+X = A by unfold X; abel] at d
  unfold slope
  rw [d, Matrix.sum_apply, tsum_eq_sum (s := range (p^n))]
  · simp [f, Matrix.smul_apply]
  · intro k hk
    have lt : p^n-1 < k := by
      simp only [mem_range, not_lt] at hk
      omega
    simp [f, Nat.choose_eq_zero_of_lt lt]

private theorem prodSmall {A B : M} (ha : small (A-1)) (hb : small (B-1)) :
    small (A*B-1) := by
  have hp : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  have h : (p : ℝ)⁻¹ ^ 2 ≤ 1 :=
    pow_le_one₀ (by positivity) (inv_lt_one_of_one_lt₀ hp).le
  rw [show A*B-1 = (A-1)*(B-1) + ((A-1)+(B-1)) by noncomm_ring]
  intro i j
  rw [Matrix.add_apply, Matrix.add_apply]
  exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le
    ((mulB _ _ (a := (p : ℝ)⁻¹ ^ 2) (b := (p : ℝ)⁻¹ ^ 2) (by positivity) (by positivity) ha hb i j).trans
      (mul_le_of_le_one_right (by positivity) h))
    ((IsUltrametricDist.norm_add_le_max _ _).trans (max_le (ha i j) (hb i j))))

private theorem prodSlope {A B : M} (h : Commute A B) (n : ℕ) :
    slope (A*B) n = slope A n + slope B n +
      (p : K)^n • (slope A n * slope B n) := by
  have pn : (p : K) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  unfold slope
  rw [h.mul_pow, smul_mul_assoc, smul_inv_smul₀ (pow_ne_zero _ pn),
    mul_smul_comm, ← smul_add, ← smul_add]
  congr 1
  noncomm_ring

/-- Entrywise membership in p² times the integral matrix lattice. -/
def deep (A : M) : Prop :=
  ∀ i j, ∃ u : ℤ_[p], (A-1) i j = (p : K)^2 * (u : K)

private theorem smallOfDeep {A : M} (h : deep A) : small (A-1) := by
  intro i j
  obtain ⟨u, hu⟩ := h i j
  rw [hu, norm_mul, norm_pow, Padic.norm_p]
  exact mul_le_of_le_one_right (by positivity) u.property

theorem mercator_mul {A B : M} (h : Commute A B) (ha : deep A) (hb : deep B) :
    mercator (A*B) = mercator A + mercator B := by
  have a := smallOfDeep ha
  have b := smallOfDeep hb
  ext i j
  have t : Tendsto (fun n : ℕ => (p : K)^n) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_norm_lt_one Padic.norm_p_lt_one
  have m : Tendsto (fun n => (slope A n * slope B n) i j) atTop
      (𝓝 ((mercator A * mercator B) i j)) := by
    simp only [Matrix.mul_apply]
    suffices ∀ S : Finset ι, Tendsto
        (fun n => ∑ k ∈ S, slope A n i k * slope B n k j) atTop
        (𝓝 (∑ k ∈ S, mercator A i k * mercator B k j)) from this _
    intro S
    induction S using Finset.induction_on with
    | empty => simp
    | @insert k S hk ih =>
      simp only [sum_insert hk]
      exact ((lim A a i k).mul (lim B b k j)).add ih
  have d := ((lim A a i j).add (lim B b i j)).add (t.mul m)
  simp only [zero_mul, add_zero] at d
  apply tendsto_nhds_unique (lim (A*B) (prodSmall a b) i j)
  simpa only [prodSlope h, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul] using d

end Q473.CommuteLog2163
