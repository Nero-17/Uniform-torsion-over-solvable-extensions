import Q473Plus.Volume.CanonicalError
import Q473Plus.Volume.HyperplaneLoss

open Filter Topology Module
namespace Q473Plus.Volume

/-- The second projection of hyperplane_loss supplies a step in either
direction, allowing a zigzag through a common twist. -/
theorem fixed_loss_step {a b t : ℕ}
    (h : (a ≤ b ∧ b ≤ a + t) ∨ (b ≤ a ∧ a ≤ b + t)) :
    |(b : ℝ) - a| ≤ (t : ℝ) := by
  have p : (b : ℝ) ≤ (a : ℝ) + t := by
    exact_mod_cast (show b ≤ a + t by omega)
  have q : (a : ℝ) ≤ (b : ℝ) + t := by
    exact_mod_cast (show a ≤ b + t by omega)
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- A bounded number of changes, with no uniformity required across
covers. Each step may have its own threshold and its own constant. -/
theorem fixed_loss_sum {m : ℕ → ℕ} {r : ℕ} (N : ℕ) (rank : ℕ → ℕ → ℕ)
    (step : ∀ j < N, ∃ C : ℝ, ∀ᶠ k in atTop,
      |(rank (j+1) k : ℝ) - rank j k| ≤ C * (m k : ℝ)^r) :
    ∃ C : ℝ, ∀ᶠ k in atTop,
      |(rank N k : ℝ) - rank 0 k| ≤ C * (m k : ℝ)^r := by
  induction N with
  | zero =>
    refine ⟨0, ?_⟩
    filter_upwards with k
    simp
  | succ n ih =>
    obtain ⟨C, hC⟩ := ih (fun j hj => step j (Nat.lt_succ_of_lt hj))
    obtain ⟨D, hD⟩ := step n (Nat.lt_succ_self n)
    refine ⟨D + C, ?_⟩
    filter_upwards [hC, hD] with k a b
    rw [add_mul]
    exact (abs_sub_le (rank (n+1) k : ℝ) (rank n k) (rank 0 k)).trans
      (add_le_add b a)

/-- The chain starts at a comparison model and ends at the canonical
sections. A common-section comparison can also be inserted as a step
using common_section_error. -/
theorem canonical_stage_of_fixed_loss {ι : Type} {r d : ℕ}
    {m : ℕ → ℕ} (hm : Tendsto m atTop atTop)
    (data : ∀ k, Restrictions ι (m k))
    (N : ℕ) (rank cost : ℕ → ℕ → ℕ)
    (last : ∀ k, rank N k = finrank ℂ (data k).P)
    (loss : ∀ j < N, ∀ᶠ k in atTop,
      (rank j k ≤ rank (j+1) k ∧ rank (j+1) k ≤ rank j k + cost j k) ∨
      (rank (j+1) k ≤ rank j k ∧ rank j k ≤ rank (j+1) k + cost j k))
    (bound : ∀ j < N, ∃ C : ℝ, ∀ᶠ k in atTop,
      (cost j k : ℝ) ≤ C * (m k : ℝ)^r)
    {v : ℝ} (h : Tendsto (fun k =>
      ((r+1).factorial : ℝ) / (d * (m k : ℝ)^(r+1)) *
        rank 0 k) atTop (𝓝 v)) :
    Tendsto (fun k => ((r+1).factorial : ℝ) / (d * (m k : ℝ)^(r+1)) *
      finrank ℂ (data k).P) atTop (𝓝 v) := by
  have step : ∀ j < N, ∃ C : ℝ, ∀ᶠ k in atTop,
      |(rank (j+1) k : ℝ) - rank j k| ≤ C * (m k : ℝ)^r := by
    intro j hj
    obtain ⟨C, hc⟩ := bound j hj
    refine ⟨C, ?_⟩
    filter_upwards [loss j hj, hc] with k hk hcost
    exact (fixed_loss_step hk).trans hcost
  obtain ⟨C, he⟩ := fixed_loss_sum (m := m) (r := r) N rank step
  have ht := (normalized_error_tendsto_zero (r := r) (C := C)
    (E := fun k => (rank N k : ℝ) - rank 0 k) hm he).div_const (d : ℝ)
  rw [zero_div] at ht
  have hsum := ht.add h
  rw [zero_add] at hsum
  apply hsum.congr'
  filter_upwards with k
  simp only [last, div_eq_mul_inv, mul_inv_rev]
  ring

end Q473Plus.Volume

