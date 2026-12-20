import Q473VolumeAllDegrees
open Filter Topology Module Q473Plus.Volume Q473Plus.Volume.Cartier
namespace Q473Plus.Cad

/-- Bigness of the canonical divisor in the section-growth formulation.
The threshold for the cover is independent of the requested section degree. -/
theorem volume_general_type_growth {ι : Type}
    (Y : ℕ → ∀ j, Resolution ι j) (r : ℕ)
    {D : ℕ → Type} [∀ n, Fintype (D n)] [∀ n, Nonempty (D n)]
    {c : ℝ} (hc : 0 < c)
    (half : ∀ᶠ n in atTop, ENNReal.ofReal c ≤
      limsup (fun j : ℕ => ENNReal.ofReal
        (((r+1).factorial : ℝ) / (j : ℝ)^(r+1) * finrank ℂ (Y n j).regular /
          (Fintype.card (D n) : ℝ))) atTop) :
    ∀ᶠ n in atTop, ∃ a : ℝ, 0 < a ∧ ∀ N : ℕ, ∃ j ≥ N,
      a * (j : ℝ)^(r+1) < (finrank ℂ (Y n j).regular : ℝ) := by
  filter_upwards [half] with n hn
  have hd : 0 < (Fintype.card (D n) : ℝ) := by positivity
  have hf : 0 < ((r+1).factorial : ℝ) := by positivity
  refine ⟨c / 2 * (Fintype.card (D n) : ℝ) / (r+1).factorial, by positivity, ?_⟩
  intro N
  by_contra! bad
  have bound : ∀ᶠ j : ℕ in atTop, ENNReal.ofReal
      (((r+1).factorial : ℝ) / (j : ℝ)^(r+1) * finrank ℂ (Y n j).regular /
        (Fintype.card (D n) : ℝ)) ≤ ENNReal.ofReal (c / 2) := by
    filter_upwards [eventually_ge_atTop N, eventually_ge_atTop 1] with j hj hj'
    have hj0 : 0 < (j : ℝ)^(r+1) := by positivity
    apply ENNReal.ofReal_le_ofReal
    rw [div_le_iff₀ hd, div_mul_eq_mul_div, div_le_iff₀ hj0]
    have h := bad j hj
    rw [div_mul_eq_mul_div, le_div_iff₀ hf] at h
    rwa [mul_comm ((r+1).factorial : ℝ)]
  have upper := limsup_le_of_le (by isBoundedDefault) bound
  exact (not_lt_of_ge (hn.trans upper))
    ((ENNReal.ofReal_lt_ofReal_iff hc).mpr (half_lt_self hc))

#print axioms volume_general_type_growth
end Q473Plus.Cad
