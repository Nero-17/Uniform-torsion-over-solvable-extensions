import Q473Plus.Exact.ExpConvolution
namespace Q473Plus.Lie
open Q473Plus.Exact Filter Topology NormedSpace
variable {p : ℕ} [Fact p.Prime] {A : Type} [NormedRing A] [NormedAlgebra ℚ_[p] A]
    [CompleteSpace A]

def diskSeries (f : ℚ_[p] → A) : Prop :=
  ∃ a : ℕ → A, ∀ t : ℚ_[p], ‖t‖ ≤ 1 → HasSum (fun n => t^n • a n) (f t)

theorem disk_unique {f g : ℚ_[p] → A} (hf : diskSeries f) (hg : diskSeries g)
    (eq : ∀ᶠ t in 𝓝 (0 : ℚ_[p]), f t = g t) : f 1 = g 1 := by
  obtain ⟨a,ha⟩ := hf
  obtain ⟨b,hb⟩ := hg
  have localSeries (F : ℚ_[p] → A) (c : ℕ → A)
      (h : ∀ t : ℚ_[p], ‖t‖ ≤ 1 → HasSum (fun n => t^n • c n) (F t)) :
      HasFPowerSeriesAt F (coefficientSeries ℚ_[p] c) 0 := by
    rw [hasFPowerSeriesAt_iff]
    filter_upwards [Metric.closedBall_mem_nhds (0 : ℚ_[p]) zero_lt_one] with t ht
    simp only [zero_add,coefficientSeries_coeff]
    exact h t (by simpa using ht)
  have e := (localSeries f a ha).eq_formalMultilinearSeries_of_eventually (localSeries g b hb) eq
  have ab : a = b := by
    funext n
    rw [← coefficientSeries_coeff (K := ℚ_[p]) a n,e,coefficientSeries_coeff]
  subst b
  exact (ha 1 (by simp)).unique (hb 1 (by simp))

theorem disk_exp (x : A)
    (small : ∀ t : ℚ_[p], ‖t‖ ≤ 1 → t • x ∈ Metric.eball (0 : A) (expSeries ℚ_[p] A).radius) :
    diskSeries (fun t : ℚ_[p] => exp (t • x)) := by
  refine ⟨expCoeffs p x,fun t ht => ?_⟩
  have h := small t ht
  have hr := lt_of_le_of_lt bot_le (Metric.mem_eball.mp h)
  have hs := (hasFPowerSeriesOnBall_exp_of_radius_pos hr).hasSum h
  rw [zero_add] at hs
  convert hs using 1
  funext n
  rw [expSeries_apply_eq,smul_pow,expCoeffs,smul_comm]
def absoluteDisk (f : ℚ_[p] → A) : Prop :=
  ∃ a : ℕ → A, ∀ t : ℚ_[p], ‖t‖ ≤ 1 → HasSum (fun n => t^n • a n) (f t) ∧
    Summable (fun n => ‖t^n • a n‖)

omit [CompleteSpace A] in
theorem absoluteDisk.disk {f : ℚ_[p] → A} (h : absoluteDisk f) : diskSeries f := by
  obtain ⟨a,ha⟩ := h
  exact ⟨a,fun t ht => (ha t ht).1⟩

theorem absoluteDisk.mul {f g : ℚ_[p] → A} (hf : absoluteDisk f) (hg : absoluteDisk g) :
    absoluteDisk (fun t => f t * g t) := by
  obtain ⟨a,ha⟩ := hf
  obtain ⟨b,hb⟩ := hg
  refine ⟨orderedConvolution a b,fun t ht => ?_⟩
  obtain ⟨fa,sa⟩ := ha t ht
  obtain ⟨fb,sb⟩ := hb t ht
  have e : (fun n => t^n • orderedConvolution a b n) =
      (fun n => ∑ ij ∈ Finset.HasAntidiagonal.antidiagonal n, (t^ij.1 • a ij.1) * (t^ij.2 • b ij.2)) := by
    funext n
    rw [orderedConvolution,Finset.smul_sum]
    apply Finset.sum_congr rfl
    intro ij hij
    simp only [smul_mul_assoc,mul_smul_comm,← mul_smul,← pow_add,
      Nat.add_comm ij.2 ij.1,Finset.HasAntidiagonal.mem_antidiagonal.mp hij]
  constructor
  · dsimp only; rw [e,← fa.tsum_eq,← fb.tsum_eq,tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm sa sb]
    exact (summable_sum_mul_antidiagonal_of_summable_norm' sa fa.summable sb fb.summable).hasSum
  · have s := summable_sum_mul_antidiagonal_of_summable_norm' sa.norm sa sb.norm sb
    apply Summable.of_nonneg_of_le (fun n => norm_nonneg _) _ s
    intro n
    rw [congrFun e n]
    exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun _ _ => norm_mul_le _ _)

theorem absolute_exp (x : A)
    (small : ∀ t : ℚ_[p], ‖t‖ ≤ 1 → t • x ∈ Metric.eball (0 : A) (expSeries ℚ_[p] A).radius) :
    absoluteDisk (fun t : ℚ_[p] => exp (t • x)) := by
  refine ⟨expCoeffs p x,fun t ht => ?_⟩
  have h := small t ht
  have hr := lt_of_le_of_lt bot_le (Metric.mem_eball.mp h)
  have hs := (hasFPowerSeriesOnBall_exp_of_radius_pos hr).hasSum h
  rw [zero_add] at hs
  have e (n : ℕ) : t^n • expCoeffs p x n = expSeries ℚ_[p] A n (fun _ => t • x) := by
    rw [expSeries_apply_eq,smul_pow,expCoeffs,smul_comm]
  simp only [e]
  exact ⟨hs,(expSeries ℚ_[p] A).summable_norm_apply h⟩
end Q473Plus.Lie
