import Mathlib
namespace Q473Plus.Exact.Words
open Filter Topology NormedSpace
variable {p : ℕ} [Fact p.Prime] {A : Type*} [NormedRing A] [NormedAlgebra ℚ_[p] A]
    [CompleteSpace A] [IsUltrametricDist A]

private theorem twistSum {ι : Type*} {a : ι → A} (ha : Summable a) {t : ι → ℚ_[p]}
    (ht : ∀ i, ‖t i‖ ≤ 1) : Summable (fun i => t i • a i) := by
  rw [NonarchimedeanAddGroup.summable_iff_tendsto_cofinite_zero, Metric.tendsto_nhds] at *
  intro ε hε
  filter_upwards [ha ε hε] with i hi
  simp only [dist_zero_right] at *
  exact lt_of_le_of_lt ((norm_smul_le _ _).trans
    (mul_le_of_le_one_left (norm_nonneg _) (ht i))) hi

private theorem powersExpand {a : ℕ → A} (ha : Summable a) {r : ℝ} (hr : 0 ≤ r)
    (h : ∀ n, ‖a n‖ ≤ r) (k : ℕ) :
    ∃ c : ℕ → A, Summable c ∧ (∀ n, ‖c n‖ ≤ ‖(1 : A)‖ * r^k) ∧
      ∀ t : ℚ_[p], ‖t‖ ≤ 1 → (∑' n, t^n • a n)^k = ∑' n, t^n • c n := by
  let : NonarchimedeanRing A := ⟨NonarchimedeanAddGroup.is_nonarchimedean⟩
  induction k with
  | zero =>
    refine ⟨fun n => if n = 0 then 1 else 0, summable_of_ne_finset_zero (s := {0}) ?_, ?_, ?_⟩
    · simp; grind
    · intro n
      by_cases hn : n = 0 <;> simp [hn]
    · intro t ht
      simp [smul_ite]
  | succ k ih =>
    obtain ⟨c,hc,b,e⟩ := ih
    refine ⟨_, summable_sum_mul_antidiagonal_of_summable_mul (hc.mul_of_nonarchimedean ha), ?_, ?_⟩
    · intro n
      generalize Finset.HasAntidiagonal.antidiagonal n = s
      induction s using Finset.induction_on with
      | empty => simp; positivity
      | @insert z s hz ih =>
        rw [Finset.sum_insert hz]
        refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ih)
        rw [pow_succ, ← mul_assoc]
        exact (norm_mul_le _ _).trans (mul_le_mul (b _) (h _) (norm_nonneg _) (by positivity))
    · intro t ht
      have u (n : ℕ) : ‖t^n‖ ≤ 1 := by rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) ht
      have tc := twistSum hc u
      have ta := twistSum ha u
      rw [pow_succ, e t ht, tc.tsum_mul_tsum_eq_tsum_sum_antidiagonal ta (tc.mul_of_nonarchimedean ta)]
      refine tsum_congr fun n => ?_
      rw [Finset.smul_sum]
      refine Finset.sum_congr rfl fun z hz => ?_
      rw [smul_mul_assoc, mul_smul_comm, smul_smul, ← pow_add, Finset.HasAntidiagonal.mem_antidiagonal.mp hz]

private theorem doubleSum {c : ℕ → ℕ → A} (hc : ∀ k, Summable (c k))
    {u : ℕ → ℝ} (hu : Tendsto u atTop (𝓝 0)) (h : ∀ k n, ‖c k n‖ ≤ u k) :
    Summable (Function.uncurry c) := by
  rw [NonarchimedeanAddGroup.summable_iff_tendsto_cofinite_zero, Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨K,hK⟩ := eventually_atTop.1 (hu.eventually (gt_mem_nhds hε))
  rw [eventually_cofinite]
  have aux (k : ℕ) : {n | ¬dist (c k n) 0 < ε}.Finite :=
    eventually_cofinite.mp (Metric.tendsto_nhds.mp
      ((NonarchimedeanAddGroup.summable_iff_tendsto_cofinite_zero _).mp (hc k)) ε hε)
  refine ((Set.finite_Iio K).biUnion fun k _ => (aux k).image (Prod.mk k)).subset ?_
  rintro ⟨k,n⟩ hn
  have hk : k < K := by
    by_contra! ge
    exact hn (by simpa using (h k n).trans_lt (hK k ge))
  exact Set.mem_biUnion hk ⟨n,hn,rfl⟩

theorem exp_scalar_expansion (p : ℕ) [Fact p.Prime] {A : Type*} [NormedRing A]
    [NormedAlgebra ℚ_[p] A] [CompleteSpace A] [IsUltrametricDist A]
    {a : ℕ → A} (ha : Summable a) (h : ∀ n, ‖a n‖ ≤ ((p : ℝ)⁻¹)^2) :
    ∃ b : ℕ → A, Summable b ∧ ∀ t : ℚ_[p], ‖t‖ ≤ 1 →
      exp (∑' n, t^n • a n) = ∑' n, t^n • b n := by
  choose c hc b e using powersExpand (p := p) ha (by positivity) h
  let d (k n : ℕ) := (k.factorial : ℚ_[p])⁻¹ • c k n
  have hp : 1 < (p : ℝ) := by exact_mod_cast (Fact.out : p.Prime).one_lt
  have hz : (p : ℝ) ≠ 0 := by linarith
  have hu : Tendsto (fun k : ℕ => ‖(1 : A)‖ * ((p : ℝ)⁻¹)^k) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity : 0 ≤ (p : ℝ)⁻¹)
      (inv_lt_one_of_one_lt₀ hp)).const_mul ‖(1 : A)‖
  have hd : Summable (Function.uncurry d) := by
    refine doubleSum (fun k => (hc k).const_smul _) hu ?_
    intro k n
    have hf : ‖(k.factorial : ℚ_[p])⁻¹‖ ≤ (p : ℝ)^k := by
      rw [norm_inv,Padic.norm_eq_zpow_neg_valuation (Nat.cast_ne_zero.mpr k.factorial_ne_zero),
        Padic.valuation_natCast,zpow_neg,zpow_natCast,inv_inv]
      exact pow_le_pow_right₀ hp.le (multiplicity_factorial_le p k)
    refine (norm_smul_le _ _).trans ((mul_le_mul hf (b k n) (norm_nonneg _) (by positivity)).trans ?_)
    rw [mul_left_comm, ← mul_pow, pow_two, ← mul_assoc, mul_inv_cancel₀ hz, one_mul]
  refine ⟨_,hd.prod_symm.prod,?_⟩
  intro t ht
  have u (n : ℕ) : ‖t^n‖ ≤ 1 := by rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) ht
  have v : Summable (Function.uncurry fun k n => t^n • d k n) :=
    twistSum hd (fun z => u z.2)
  rw [exp_eq_tsum ℚ_[p]]
  change (∑' k : ℕ, (k.factorial : ℚ_[p])⁻¹ • (∑' n, t^n • a n)^k) =
    ∑' n, t^n • (∑' k, d k n)
  calc
    _ = ∑' k, ∑' n, t^n • d k n := by
      refine tsum_congr fun k => ?_
      rw [e k t ht, ← (twistSum (hc k) u).tsum_const_smul]
      exact tsum_congr fun n => smul_comm _ _ _
    _ = ∑' n, ∑' k, t^n • d k n := v.tsum_comm.symm
    _ = _ := tsum_congr fun n => (hd.prod_symm.prod_factor n).tsum_const_smul _

end Q473Plus.Exact.Words
