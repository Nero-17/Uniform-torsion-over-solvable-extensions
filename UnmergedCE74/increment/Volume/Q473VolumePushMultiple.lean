import Q473VolumePushDrop

open Filter Topology
namespace Q473Plus.Cad

/-- Restrict to any peak subsequence of the fixed divisible powers.
No eventual polynomial formula for sections of a big divisor is needed. -/
theorem volume_push_multiple_peak (q : ℕ) (hq : 0 < q)
    (s : ℕ → ℕ) (hs : StrictMono s) (r d : ℕ) (B : ℝ)
    (up base : ℕ → ℕ) (v : ℝ)
    (err : ∀ᶠ m in atTop, q ∣ m →
      |(up m : ℝ) - (d : ℝ) * base m| ≤ (d : ℝ) * (B * (m : ℝ)^r))
    (peak : Tendsto (fun k => (base (q * s k) : ℝ) /
      ((q * s k : ℕ) : ℝ)^(r+1)) atTop (𝓝 v)) :
    Tendsto (fun k => ((up (q * s k) : ℝ) - (d : ℝ) * base (q * s k)) /
      ((q * s k : ℕ) : ℝ)^(r+1)) atTop (𝓝 0) ∧
    Tendsto (fun k => (up (q * s k) : ℝ) /
      ((q * s k : ℕ) : ℝ)^(r+1)) atTop (𝓝 ((d : ℝ) * v)) := by
  let m := fun k => q * s k
  have hm : Tendsto m atTop atTop := by
    apply tendsto_atTop.2
    intro b
    filter_upwards [hs.tendsto_atTop.eventually (eventually_ge_atTop b)] with k hk
    exact hk.trans (Nat.le_mul_of_pos_left _ hq)
  have small : Tendsto (fun k => (d : ℝ) * B / (m k : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.comp hm)
  let a := fun k => ((up (m k) : ℝ) - (d : ℝ) * base (m k)) / (m k : ℝ)^(r+1)
  have bound : ∀ᶠ k in atTop, |a k| ≤ (d : ℝ) * B / (m k : ℝ) := by
    filter_upwards [hm.eventually err, hm.eventually (eventually_gt_atTop 0)] with k h hk
    have pos : 0 < (m k : ℝ) := by exact_mod_cast hk
    dsimp only [a]
    rw [abs_div, abs_of_pos (pow_pos pos _)]
    calc
      _ ≤ (d : ℝ) * (B * (m k : ℝ)^r) / (m k : ℝ)^(r+1) :=
        div_le_div_of_nonneg_right (h (dvd_mul_right q (s k))) (by positivity)
      _ = _ := by rw [pow_succ]; field_simp
  have zero : Tendsto a atTop (𝓝 0) := by
    have neg := small.neg
    rw [neg_zero] at neg
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' neg small
      (bound.mono fun _ h => (abs_le.mp h).1)
      (bound.mono fun _ h => (abs_le.mp h).2)
  refine ⟨zero, ?_⟩
  have sum := zero.add (peak.const_mul (d : ℝ))
  rw [zero_add] at sum
  apply sum.congr'
  filter_upwards with k
  dsimp only [a, m]
  ring

#print axioms volume_push_multiple_peak
end Q473Plus.Cad
