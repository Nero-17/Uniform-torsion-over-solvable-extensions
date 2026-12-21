import Q473VolumeGeneralTypeGrowth

open Filter Module Q473Plus.Volume Q473Plus.Volume.Cartier
namespace Q473Plus.Cad

/-- Every prescribed bound of one lower degree is exceeded on arbitrarily
large positive degrees of the same resolution. -/
theorem volume_regular_ratio_unbounded {ι : Type}
    (Y : ℕ → ∀ j, Resolution ι j) (r : ℕ)
    {D : ℕ → Type} [∀ n, Fintype (D n)] [∀ n, Nonempty (D n)]
    {c : ℝ} (hc : 0 < c)
    (half : ∀ᶠ n in atTop, ENNReal.ofReal c ≤
      limsup (fun j : ℕ => ENNReal.ofReal
        (((r+1).factorial : ℝ) / (j : ℝ)^(r+1) * finrank ℂ (Y n j).regular /
          (Fintype.card (D n) : ℝ))) atTop) :
    ∀ᶠ n in atTop, ∀ B : ℝ, ∀ N : ℕ, ∃ j ≥ N, 0 < j ∧
      B < (finrank ℂ (Y n j).regular : ℝ) / (j : ℝ)^r := by
  filter_upwards [volume_general_type_growth Y r (D := D) hc half] with n hn
  obtain ⟨a, ha, growth⟩ := hn
  intro B N
  obtain ⟨M, hM⟩ := exists_nat_gt (B / a)
  obtain ⟨j, hj, large⟩ := growth (max N (M + 1))
  have hjpos : 0 < j := by omega
  have hMj : (M : ℝ) ≤ j := by exact_mod_cast (show M ≤ j by omega)
  have hB := (div_lt_iff₀ ha).mp (hM.trans_le hMj)
  refine ⟨j, by omega, hjpos, (lt_div_iff₀ (by positivity : 0 < (j : ℝ)^r)).mpr ?_⟩
  calc
    B * (j : ℝ)^r < ((j : ℝ) * a) * (j : ℝ)^r :=
      mul_lt_mul_of_pos_right hB (by positivity)
    _ = a * (j : ℝ)^(r+1) := by rw [pow_succ]; ring
    _ < _ := large

#print axioms volume_regular_ratio_unbounded
end Q473Plus.Cad
