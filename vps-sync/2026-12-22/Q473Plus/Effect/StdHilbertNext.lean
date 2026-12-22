import Q473Plus.Effect.StdHilbertValues
import Q473Plus.Effect.StdPowRatio
import Q473Plus.Effect.ChartCountChoose
namespace Q473Plus.Effect.RankTables.StandardChart
open Q473Plus.Effect.Atlas Q473Plus.Effect.Atlas.Query

theorem chartCount_growth (r t : ℕ) (ht : 1 ≤ t) :
    chartCount r (t+1) * (t+1) = (r+t) * chartCount r t := by
  rw [chart_count_choose,chart_count_choose,← Nat.add_assoc,Nat.add_sub_cancel]
  have h := Nat.add_one_mul_choose_eq (r+t-1) t
  rw [Nat.sub_add_cancel (by omega : 1 ≤ r+t)] at h
  exact h.symm

theorem chartCount_power (r a c : ℕ) (hr : 4^a ≤ r) (hc : c ≤ r) (t : ℕ) :
    c * (t+1)^a ≤ chartCount r (t+1) := by
  induction t with
  | zero => simpa [chart_count_choose] using hc
  | succ t ih =>
    have h : 1 ≤ t+1 := Nat.succ_pos t
    have rat : (t+1+1)^(a+1) ≤ (r+(t+1)) * (t+1)^a := by
      by_cases ha : a = 0
      · subst a
        simp only [pow_zero] at hr
        simp only [zero_add,pow_one,pow_zero,mul_one]
        omega
      have e : 2^(a+1) ≤ r := by
        calc
          _ ≤ 2^(2*a) := Nat.pow_le_pow_right (by decide) (by omega)
          _ = 4^a := by rw [pow_mul]; rfl
          _ ≤ r := hr
      exact (pow_ratio a (t+1) h).trans (Nat.mul_le_mul_right _ (by omega))
    apply Nat.le_of_mul_le_mul_right _ (by omega : 0 < t+1+1)
    rw [chartCount_growth r (t+1) h,mul_assoc,← pow_succ]
    exact (Nat.mul_le_mul_left c rat).trans (by
      rw [mul_left_comm]
      exact Nat.mul_le_mul_left _ ih)

theorem hilbertX_next (m d : ℕ) :
    hilbertX m (d+1) ≤ chartCount (embeddingRank m) (d+1) := by
  rw [hilbertX,mul_pow]
  exact chartCount_power _ _ _ (embedding_ge m) le_rfl d

theorem hilbertG_next (m d : ℕ) :
    hilbertG m (d+1) ≤ chartCount (graphWidth m) (d+1) := by
  rw [hilbertG,mul_pow,← mul_assoc]
  apply chartCount_power _ _ _ (graph_ge m)
  simpa only [hilbertG,mul_one] using hilbertG_one m
end Q473Plus.Effect.RankTables.StandardChart

