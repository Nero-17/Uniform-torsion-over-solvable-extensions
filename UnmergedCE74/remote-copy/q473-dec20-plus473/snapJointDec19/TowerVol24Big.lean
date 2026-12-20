import TowerVol24Descent
import TowerVol24Error
open Filter Module
namespace Q473Plus.Cad

theorem tower_vol24_big {m : ℕ → ℕ} (hm : Tendsto m atTop atTop)
    (r : ℕ) {d : ℕ} (hd : 0 < d) (L U R : ℕ → ℕ)
    (compare : ∀ᶠ k in atTop, U k ≤ d * (L k + R k))
    (bound : ∃ C : ℝ, ∀ᶠ k in atTop,
      ((d * R k : ℕ) : ℝ) ≤ C * (m k : ℝ)^r)
    {c : ℝ} (hc : 0 < c)
    (big : ∃ᶠ k in atTop, c ≤
      ((r+1).factorial : ℝ) / (m k : ℝ)^(r+1) * U k) :
    ∃ᶠ k in atTop, c / (2 * (d : ℝ)) ≤
      ((r+1).factorial : ℝ) / (m k : ℝ)^(r+1) * L k := by
  obtain ⟨C,hC⟩ := bound
  have ht : Tendsto (fun k => (m k : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp hm
  refine big.mp ?_
  filter_upwards [compare,hC,ht.eventually (eventually_gt_atTop (0 : ℝ)),
    ht.eventually (eventually_ge_atTop (2 * ((r+1).factorial : ℝ) * C / c))]
    with k hk herr hpos hlarge hbig
  have hh : (U k : ℝ) ≤ (d : ℝ) * (L k : ℝ) + ((d * R k : ℕ) : ℝ) := by
    rw [Nat.mul_add] at hk
    exact_mod_cast hk
  have hsmall : ((r+1).factorial : ℝ) / (m k : ℝ)^(r+1) * ((d * R k : ℕ) : ℝ)
      ≤ c / 2 := by
    refine (mul_le_mul_of_nonneg_left herr (by positivity :
        0 ≤ ((r+1).factorial : ℝ) / (m k : ℝ)^(r+1))).trans ?_
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity : 0 < (m k : ℝ)^(r+1)), pow_succ]
    have hmul := mul_le_mul_of_nonneg_right ((div_le_iff₀ hc).mp hlarge)
      (pow_nonneg hpos.le r)
    linarith only [hmul]
  have htotal := hbig.trans (mul_le_mul_of_nonneg_left hh
    (by positivity : 0 ≤ ((r+1).factorial : ℝ) / (m k : ℝ)^(r+1)))
  apply (div_le_iff₀ (by positivity : 0 < 2 * (d : ℝ))).2
  linarith only [htotal,hsmall]

#print axioms tower_vol24_big
end Q473Plus.Cad
