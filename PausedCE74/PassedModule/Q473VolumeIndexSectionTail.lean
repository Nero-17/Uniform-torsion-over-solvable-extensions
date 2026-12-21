import Q473VolumeChartAtlasRays
open Filter Topology Module Q473Plus.Volume Q473Plus.Volume.Cartier
namespace Q473Plus.Cad
theorem volume_index_section_tail {Γ₀ D : Type} [Group Γ₀]
    (N : ℕ → Subgroup Γ₀) [∀ n, Fintype (Γ₀ ⧸ N n)]
    (r : ℕ) (Y : ℕ → ∀ j, Resolution D j)
    (peak : ∃ a : ℝ, 0 < a ∧
      (∀ φ : ℕ → ℕ, Tendsto φ atTop atTop → ENNReal.ofReal a ≤
        liminf (fun n : ℕ => limsup (fun j : ℕ => ENNReal.ofReal
          (((r+1).factorial : ℝ) / (j : ℝ)^(r+1) *
            finrank ℂ (Y (φ n) j).regular / Fintype.card (Γ₀ ⧸ N (φ n)))) atTop) atTop) ∧
      ∀ b : ENNReal, b < ENNReal.ofReal a → ∀ᶠ n in atTop,
        ∀ M : ℕ, ∃ j ≥ M, 0 < j ∧ b < ENNReal.ofReal
          (((r+1).factorial : ℝ) / (j : ℝ)^(r+1) * finrank ℂ (Y n j).regular / Fintype.card (Γ₀ ⧸ N n))) :
    (∀ φ : ℕ → ℕ, Tendsto φ atTop atTop →
      0 < liminf (fun n : ℕ => limsup (fun j : ℕ => ENNReal.ofReal
        (((r+1).factorial : ℝ) / (j : ℝ)^(r+1) *
          finrank ℂ (Y (φ n) j).regular / (N (φ n)).index)) atTop) atTop) ∧
    ∃ M : ℕ, ∀ n ≥ M, ∀ B : ℕ, ∃ j > B, ∃ s : (Y n j).regular, s ≠ 0 := by
  have idx (n : ℕ) : (N n).index = Fintype.card (Γ₀ ⧸ N n) := by
    change Nat.card (Γ₀ ⧸ N n) = _
    exact Nat.card_eq_fintype_card
  obtain ⟨a, ha, sub, tail⟩ := peak
  have pos := ENNReal.ofReal_pos.mpr ha
  constructor
  · intro φ hφ
    simp only [idx]
    exact pos.trans_le (sub φ hφ)
  · obtain ⟨M, hM⟩ := eventually_atTop.1 (tail 0 pos)
    refine ⟨M, ?_⟩
    intro n hn B
    obtain ⟨j, hj, _, high⟩ := hM n hn (B + 1)
    refine ⟨j, hj, ?_⟩
    by_contra! hzero
    haveI : Subsingleton (Y n j).regular :=
      ⟨fun x y => (hzero x).trans (hzero y).symm⟩
    have hz : finrank ℂ (Y n j).regular = 0 := finrank_zero_of_subsingleton
    simp [hz] at high
#print axioms volume_index_section_tail
end Q473Plus.Cad
