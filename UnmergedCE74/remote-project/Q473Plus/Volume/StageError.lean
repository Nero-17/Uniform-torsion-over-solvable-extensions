import Q473Plus.Volume.StageGeometry
import Q473Plus.Volume.RankDescent
import Q473Plus.Volume.Full

open Filter Topology Module

namespace Q473Plus.Volume

/-- Each cover has its own error bound. Only the degree sequence is shared. -/
theorem stage_limit_of_rank_error {r d : ℕ} (hd : 0 < d)
    {m : ℕ → ℕ} (hm : Tendsto m atTop atTop)
    (upstairs : ℕ → ℕ) (reference : ℕ → ℝ) {v : ℝ}
    (h : Tendsto (fun k => ((r+1).factorial : ℝ) / (m k : ℝ)^(r+1) *
      reference k) atTop (𝓝 v))
    (err : ∃ C : ℝ, ∀ᶠ k in atTop,
      |(upstairs k : ℝ) - d * reference k| ≤ C * (m k : ℝ)^r) :
    Tendsto (fun k => ((r+1).factorial : ℝ) / (d * (m k : ℝ)^(r+1)) *
      upstairs k) atTop (𝓝 v) := by
  obtain ⟨C, he⟩ := err
  have ht := (normalized_error_tendsto_zero (r := r) (C := C)
    (E := fun k => (upstairs k : ℝ) - d * reference k) hm he).add
      (h.const_mul (d : ℝ))
  rw [zero_add] at ht
  apply normalized_finite_volume (m := fun k => (m k : ℝ)^(r+1))
    (a := fun k => (upstairs k : ℝ)) (factor := ((r+1).factorial : ℝ)) hd
  apply ht.congr'
  filter_upwards with k
  ring

/-- The two inputs of StageGeometry.ofFiber. The reference sequence for
the canonical sections may vary with the stage. -/
theorem stage_limits_of_rank_errors {ι : Type} {r : ℕ}
    {S : ℕ → Type} [∀ n, Fintype (S n)] (pos : ∀ n, 0 < Fintype.card (S n))
    {m : ℕ → ℕ} (hm : Tendsto m atTop atTop)
    (data : ℕ → ∀ k, Restrictions ι (m k))
    (source : ℕ → ℝ) (target : ℕ → ℕ → ℝ) {base : ℝ} {canonical : ℕ → ℝ}
    (hs : Tendsto (fun k => ((r+1).factorial : ℝ) / (m k : ℝ)^(r+1) *
      source k) atTop (𝓝 base))
    (ht : ∀ n, Tendsto (fun k => ((r+1).factorial : ℝ) / (m k : ℝ)^(r+1) *
      target n k) atTop (𝓝 (canonical n)))
    (es : ∀ n, ∃ C : ℝ, ∀ᶠ k in atTop,
      |(finrank ℂ ((data n k).V 0) : ℝ) - Fintype.card (S n) * source k| ≤
        C * (m k : ℝ)^r)
    (et : ∀ n, ∃ C : ℝ, ∀ᶠ k in atTop,
      |(finrank ℂ (data n k).P : ℝ) - Fintype.card (S n) * target n k| ≤
        C * (m k : ℝ)^r) :
    (∀ n, Tendsto (fun k =>
      (Nat.factorial (r+1) : ℝ) / (Fintype.card (S n) * (m k : ℝ) ^ (r+1)) *
        finrank ℂ ((data n k).V 0)) atTop (𝓝 base)) ∧
    (∀ n, Tendsto (fun k =>
      (Nat.factorial (r+1) : ℝ) / (Fintype.card (S n) * (m k : ℝ) ^ (r+1)) *
        finrank ℂ (data n k).P) atTop (𝓝 (canonical n))) := by
  exact ⟨fun n => stage_limit_of_rank_error (r := r) (pos n) hm
      (fun k => finrank ℂ ((data n k).V 0)) source hs (es n),
    fun n => stage_limit_of_rank_error (r := r) (pos n) hm
      (fun k => finrank ℂ (data n k).P) (target n) (ht n) (et n)⟩

end Q473Plus.Volume

