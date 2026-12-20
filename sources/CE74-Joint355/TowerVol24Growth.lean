import TowerAtlasSubsequence
import TowerGrowthBound

open Filter Topology Module
namespace Q473Plus.Cad

theorem tower_vol24_growth {m : ℕ → ℕ} (hm : Tendsto m atTop atTop)
    (r : ℕ) (d : ℕ → ℕ) (hd : ∀ n, 0 < d n)
    (L : ℕ → ℕ) (H : ℕ → ℕ → ℕ) (base : ℝ)
    (sub : ℕ → ℕ) (hs : StrictMono sub)
    (peak : Tendsto (fun j => ((r+1).factorial : ℝ) /
      (m (sub j) : ℝ)^(r+1) * L (sub j)) atTop (𝓝 base))
    (err : ℕ → ℕ → ℕ)
    (compare : ∀ n, ∀ᶠ k in atTop, d n * L k ≤ H n k + err n k)
    (bound : ∀ n, ∃ C : ℝ, ∀ᶠ k in atTop,
      (err n k : ℝ) ≤ C * (m k : ℝ)^r) :
    ∀ n t, t < (d n : ℝ) * base → ∀ N : ℕ, ∃ k ≥ N,
      t < ((r+1).factorial : ℝ) / (m k : ℝ)^(r+1) * H n k := by
  intro n t ht N
  obtain ⟨C, hc⟩ := bound n
  have zero : Tendsto (fun k => ((r+1).factorial : ℝ) * C / (m k : ℝ))
      atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.comp hm)
  have lim := (peak.const_mul (d n : ℝ)).sub (zero.comp hs.tendsto_atTop)
  rw [sub_zero] at lim
  have good : ∀ᶠ k in atTop, N ≤ k ∧ 0 < m k ∧ d n * L k ≤ H n k + err n k ∧
      (err n k : ℝ) ≤ C * (m k : ℝ)^r :=
    (eventually_ge_atTop N).and ((hm.eventually (eventually_gt_atTop 0)).and
      ((compare n).and hc))
  obtain ⟨j, hj, hn, hp, hg, he⟩ :=
    ((lim.eventually (lt_mem_nhds ht)).and (hs.tendsto_atTop.eventually good)).exists
  refine ⟨sub j, hn, ?_⟩
  have hg' : (d n : ℝ) * L (sub j) ≤ (H n (sub j) : ℝ) + err n (sub j) := by
    exact_mod_cast hg
  have hmul := mul_le_mul_of_nonneg_left (hg'.trans (add_le_add le_rfl he))
    (show 0 ≤ ((r+1).factorial : ℝ) / (m (sub j) : ℝ)^(r+1) by positivity)
  refine lt_of_lt_of_le hj ?_
  change (d n : ℝ) * (((r+1).factorial : ℝ) / (m (sub j) : ℝ)^(r+1) * L (sub j)) -
    ((r+1).factorial : ℝ) * C / (m (sub j) : ℝ) ≤ _
  have cancel : ((r+1).factorial : ℝ) / (m (sub j) : ℝ)^(r+1) *
      (C * (m (sub j) : ℝ)^r) = ((r+1).factorial : ℝ) * C / (m (sub j) : ℝ) := by
    have nz : (m (sub j) : ℝ) ≠ 0 := by positivity
    rw [pow_succ]
    field_simp
  rw [mul_add, cancel] at hmul
  linarith only [hmul]

#print axioms tower_vol24_growth
end Q473Plus.Cad
