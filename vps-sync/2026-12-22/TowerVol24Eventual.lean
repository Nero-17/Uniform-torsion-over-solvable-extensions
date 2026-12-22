import TowerVol24Limit
open Filter Topology
namespace Q473Plus.Cad

theorem tower_vol24_eventual_positive (vol : ℕ → ℝ) (d : ℕ → ℕ)
    (h : 0 < liminf (fun n => ENNReal.ofReal (vol n / (d n : ℝ))) atTop) :
    ∀ᶠ n in atTop, 0 < vol n := by
  let S := {a : ENNReal | ∀ᶠ n in atTop, a ≤ ENNReal.ofReal (vol n / (d n : ℝ))}
  change 0 < sSup S at h
  have ex : ∃ a ∈ S, 0 < a := by
    by_contra! no
    exact h.not_ge (sSup_le no)
  obtain ⟨a, ha, pos⟩ := ex
  change ∀ᶠ n in atTop, a ≤ ENNReal.ofReal (vol n / (d n : ℝ)) at ha
  filter_upwards [ha] with n hn
  have hp := ENNReal.ofReal_pos.mp (pos.trans_le hn)
  by_contra! bad
  exact hp.not_ge (div_nonpos_of_nonpos_of_nonneg bad (Nat.cast_nonneg _))

#print axioms tower_vol24_eventual_positive
end Q473Plus.Cad
