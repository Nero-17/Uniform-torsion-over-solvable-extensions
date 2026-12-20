import Q473VolumePush
import TowerPolyNormalized

open Filter Topology
namespace Q473Plus.Cad

/-- Apply only to section counts with eventual Hilbert presentations. -/
theorem volume_push_hilbert_drop {m : ℕ → ℕ} (hm : Tendsto m atTop atTop)
    (p q : Polynomial ℝ) (r d : ℕ) (B : ℝ)
    (hp : p.natDegree ≤ r + 1) (hq : q.natDegree ≤ r + 1)
    (up base : ℕ → ℕ)
    (hu : ∀ᶠ k in atTop, (up k : ℝ) = p.eval (m k : ℝ))
    (hb : ∀ᶠ k in atTop, (base k : ℝ) = q.eval (m k : ℝ))
    (err : ∀ᶠ k in atTop, |(up k : ℝ) - (d : ℝ) * base k| ≤
      (d : ℝ) * (B * (m k : ℝ)^r)) :
    (p - Polynomial.C (d : ℝ) * q).degree < ((r + 1 : ℕ) : WithBot ℕ) := by
  let f := p - Polynomial.C (d : ℝ) * q
  have deg : f.natDegree ≤ r + 1 := by
    refine le_trans (Polynomial.natDegree_sub_le _ _) (max_le hp ?_)
    refine le_trans Polynomial.natDegree_mul_le ?_
    simpa only [Polynomial.natDegree_C, zero_add] using hq
  have lim := (tower_poly_normalized hm f (r + 1) deg).abs
  have small : Tendsto (fun k => (d : ℝ) * B / (m k : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.comp hm)
  have hz : |f.coeff (r + 1)| ≤ 0 := by
    apply le_of_tendsto_of_tendsto lim small
    filter_upwards [hu, hb, err, hm.eventually (eventually_gt_atTop 0)] with k u b e hk
    have pos : 0 < (m k : ℝ) := by exact_mod_cast hk
    rw [u, b] at e
    change |f.eval (m k : ℝ) / (m k : ℝ)^(r+1)| ≤ _
    rw [abs_div, abs_of_pos (pow_pos pos _)]
    calc
      _ ≤ (d : ℝ) * (B * (m k : ℝ)^r) / (m k : ℝ)^(r+1) := by
        apply div_le_div_of_nonneg_right _ (by positivity)
        simpa only [f, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C] using e
      _ = _ := by rw [pow_succ]; field_simp
  have zero : f.coeff (r + 1) = 0 := abs_eq_zero.mp (le_antisymm hz (abs_nonneg _))
  change f.degree < _
  by_cases hf : f = 0
  · simp [hf]
  rw [Polynomial.degree_eq_natDegree hf]
  have strict : f.natDegree < r + 1 := by
    refine lt_of_le_of_ne deg ?_
    intro eq
    apply Polynomial.leadingCoeff_ne_zero.mpr hf
    rw [Polynomial.leadingCoeff, eq, zero]
  exact WithBot.coe_lt_coe.mpr strict

#print axioms volume_push_hilbert_drop
end Q473Plus.Cad
