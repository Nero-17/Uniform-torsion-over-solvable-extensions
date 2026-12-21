import Q473VolumeTwoSidedRank

open Filter Module Topology
namespace Q473Plus.Cad

theorem volume_two_sided_cofinal_peak
    {D : Type} [Fintype D] [Nonempty D]
    {H A S : ℕ → Type}
    [∀ k, AddCommGroup (H k)] [∀ k, Module ℂ (H k)]
    [∀ k, AddCommGroup (A k)] [∀ k, Module ℂ (A k)]
    [∀ k, AddCommGroup (S k)] [∀ k, Module ℂ (S k)]
    (r : ℕ) (m φ : ℕ → ℕ) (hφ : Tendsto φ atTop atTop)
    (bounds : ∀ᶠ k in atTop, ∃ lo hi : ℕ,
      Fintype.card D * lo ≤ finrank ℂ (A k) ∧
      finrank ℂ (A k) ≤ Fintype.card D * hi ∧
      finrank ℂ (H k) ≤ lo + finrank ℂ (S k) ∧
      hi ≤ finrank ℂ (H k) + finrank ℂ (S k))
    (small : Tendsto (fun k => ((r+1).factorial : ℝ) / (m k : ℝ)^(r+1) *
      finrank ℂ (S k)) atTop (𝓝 0))
    {c : ℝ} (base : Tendsto (fun k => ((r+1).factorial : ℝ) /
      (m (φ k) : ℝ)^(r+1) * finrank ℂ (H (φ k))) atTop (𝓝 c)) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ k in atTop,
      c - ε < ((r+1).factorial : ℝ) / (m (φ k) : ℝ)^(r+1) *
        finrank ℂ (A (φ k)) / Fintype.card D ∧
      ((r+1).factorial : ℝ) / (m (φ k) : ℝ)^(r+1) *
        finrank ℂ (A (φ k)) / Fintype.card D < c + ε := by
  intro ε hε
  have hd : 0 < (Fintype.card D : ℝ) := by exact_mod_cast Fintype.card_pos
  filter_upwards [hφ.eventually bounds, (small.comp hφ).eventually
    (gt_mem_nhds (half_pos hε)), base.eventually
    (lt_mem_nhds (show c - ε / 2 < c by linarith)), base.eventually
    (gt_mem_nhds (show c < c + ε / 2 by linarith))] with k hb hs hl hu
  obtain ⟨lo, hi, a, b, u, v⟩ := hb
  have h := abs_le.mp (volume_two_sided_rank a b u v)
  let w := ((r+1).factorial : ℝ) / (m (φ k) : ℝ)^(r+1)
  have hw : 0 ≤ w := by unfold w; positivity
  change w * finrank ℂ (S (φ k)) < ε / 2 at hs
  change c - ε / 2 < w * finrank ℂ (H (φ k)) at hl
  change w * finrank ℂ (H (φ k)) < c + ε / 2 at hu
  constructor
  · apply (lt_div_iff₀ hd).mpr
    linarith only [mul_le_mul_of_nonneg_left h.1 hw,
      mul_lt_mul_of_pos_right hs hd, mul_lt_mul_of_pos_right hl hd]
  · apply (div_lt_iff₀ hd).mpr
    linarith only [mul_le_mul_of_nonneg_left h.2 hw,
      mul_lt_mul_of_pos_right hs hd, mul_lt_mul_of_pos_right hu hd]

end Q473Plus.Cad
