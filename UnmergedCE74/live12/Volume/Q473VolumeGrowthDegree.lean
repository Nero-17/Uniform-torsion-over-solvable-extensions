import Q473VolumeGeneralTypeGrowth
open Filter Topology Module Q473Plus.Volume Q473Plus.Volume.Cartier
namespace Q473Plus.Cad

/-- The upper estimate rules out every strictly higher exponent, even
on an arbitrary unbounded subsequence of pluricanonical degrees. -/
theorem volume_growth_degree_maximal (H : ℕ → ℝ) (s : ℕ)
    (lower : ∃ a : ℝ, 0 < a ∧ ∀ N : ℕ, ∃ j ≥ N, a * (j : ℝ)^s < H j)
    (upper : ∃ b : ℝ, ∀ j : ℕ, 0 < j → H j ≤ b * (j : ℝ)^s) :
    IsGreatest {k : ℕ | ∃ a : ℝ, 0 < a ∧ ∀ N : ℕ, ∃ j ≥ N,
        a * (j : ℝ)^k < H j} s := by
  refine ⟨lower, ?_⟩
  intro k hk
  obtain ⟨a, ha, growth⟩ := hk
  obtain ⟨b, bound⟩ := upper
  by_contra! h
  obtain ⟨N, hN⟩ := exists_nat_gt (b / a)
  obtain ⟨j, hj, large⟩ := growth (max N 1)
  have hj1 : 1 ≤ (j : ℝ) := by exact_mod_cast (le_max_right N 1).trans hj
  have hNj : (N : ℝ) ≤ j := by exact_mod_cast (le_max_left N 1).trans hj
  have hba := (div_lt_iff₀ ha).mp (hN.trans_le hNj)
  have hpow : (j : ℝ)^(s+1) ≤ (j : ℝ)^k := pow_le_pow_right₀ hj1 h
  have contradiction : b * (j : ℝ)^s ≤ a * (j : ℝ)^k := by
    calc
      _ ≤ ((j : ℝ) * a) * (j : ℝ)^s :=
        mul_le_mul_of_nonneg_right hba.le (by positivity)
      _ = a * (j : ℝ)^(s+1) := by rw [pow_succ]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hpow ha.le
  exact (not_lt_of_ge (le_trans (bound j (by omega)) contradiction)) large

theorem volume_regular_growth_degree {ι : Type}
    (Y : ℕ → ∀ j, Resolution ι j) (r : ℕ)
    {D : ℕ → Type} [∀ n, Fintype (D n)] [∀ n, Nonempty (D n)]
    {c : ℝ} (hc : 0 < c)
    (half : ∀ᶠ n in atTop, ENNReal.ofReal c ≤
      limsup (fun j : ℕ => ENNReal.ofReal
        (((r+1).factorial : ℝ) / (j : ℝ)^(r+1) * finrank ℂ (Y n j).regular /
          (Fintype.card (D n) : ℝ))) atTop)
    (upper : ∀ n, ∃ b : ℝ, ∀ j : ℕ, 0 < j →
      (finrank ℂ (Y n j).regular : ℝ) ≤ b * (j : ℝ)^(r+1)) :
    ∀ᶠ n in atTop, IsGreatest {k : ℕ | ∃ a : ℝ, 0 < a ∧
      ∀ N : ℕ, ∃ j ≥ N, a * (j : ℝ)^k < (finrank ℂ (Y n j).regular : ℝ)} (r+1) := by
  filter_upwards [volume_general_type_growth Y r (D := D) hc half] with n hn
  exact volume_growth_degree_maximal (fun j => (finrank ℂ (Y n j).regular : ℝ))
    (r+1) hn (upper n)

#print axioms volume_regular_growth_degree
end Q473Plus.Cad
