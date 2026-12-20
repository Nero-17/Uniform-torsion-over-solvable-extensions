import TowerIndex
import Q473Plus.Volume.Assembly

open Filter Topology Module
namespace Q473Plus.Cad

/-- At fixed level the canonical counts need only admit their limsup
as an eventual upper bound up to arbitrary positive error. -/
theorem tower_restriction_loss {ι : Type} [Fintype ι] {r : ℕ} {m : ℕ → ℕ}
    (hm : Tendsto (fun k => (m k : ℝ)) atTop atTop)
    (data : ∀ k, Q473Plus.Volume.Restrictions ι (m k))
    (scale : ℕ → ℝ) (positive : ∀ k, 0 ≤ scale k)
    {base volume : ℝ}
    (hs : Tendsto (fun k => scale k * finrank ℂ ((data k).V 0)) atTop (𝓝 base))
    (upper : ∀ t : ℝ, volume < t → ∀ᶠ k in atTop,
      scale k * finrank ℂ (data k).P ≤ t)
    (weight : ι → ℝ) (mass : ι → ℕ) (coeff : ι → Fin r → ℝ)
    (hilbert : ∀ᶠ k in atTop, ∀ v,
      scale k * m k * finrank ℂ ((data k).W v) ≤
        weight v * (mass v : ℝ) +
          ∑ j : Fin r, coeff v j * (m k : ℝ)⁻¹ ^ (j.val + 1)) :
    base - (∑ v, weight v * (mass v : ℝ)) ≤ volume := by
  by_contra! h
  obtain ⟨t, ht, hsmall⟩ := exists_between h
  have bound : base ≤ t + ∑ v, weight v * (mass v : ℝ) := by
    refine Q473Plus.Volume.loss_on_one_cover hm hs
      (show Tendsto (fun _ : ℕ => t) atTop (𝓝 t) from tendsto_const_nhds) weight (fun v => (mass v : ℝ)) coeff ?_
    filter_upwards [hilbert, upper t ht] with k hk hu
    let D := data k
    have cost := Q473Plus.Volume.section_cost D.V D.W (m k) D.restrict D.advance
      D.advance_injective D.extend D.extend_injective
    exact (Q473Plus.Volume.normalized_section_cost (positive k) cost hk).trans
      (add_le_add hu le_rfl)
  linarith

theorem original_tower_of_restrictions {G : Type} [Group G] {ι : Type} [Fintype ι]
    (T : ℕ → Subgroup G) (anti : Antitone T) (b : ℕ)
    (finiteIndex : ∀ j, 0 < (T j).index)
    (mass : ℕ → ι → ℕ) (weight : ι → ℝ) (volume : ℕ → ℝ)
    {c : ℝ} (hc : 0 < c)
    (small : ∀ v, Tendsto (fun j => (mass j v : ℝ) /
      ((T j).comap (T b).subtype).index) atTop (𝓝 0))
    {r : ℕ} {m : ℕ → ℕ} (hm : Tendsto (fun k => (m k : ℝ)) atTop atTop)
    (data : ℕ → ∀ k, Q473Plus.Volume.Restrictions ι (m k))
    (scale : ℕ → ℝ) (positive : ∀ k, 0 ≤ scale k)
    (hs : ∀ᶠ n in atTop, Tendsto (fun k => scale k * finrank ℂ ((data n k).V 0))
      atTop (𝓝 ((((T n).comap (T b).subtype).index : ℝ) * c)))
    (upper : ∀ᶠ n in atTop, ∀ t : ℝ, volume n < t → ∀ᶠ k in atTop,
      scale k * finrank ℂ (data n k).P ≤ t)
    (coeff : ℕ → ι → Fin r → ℝ)
    (hilbert : ∀ᶠ n in atTop, ∀ᶠ k in atTop, ∀ v,
      scale k * m k * finrank ℂ ((data n k).W v) ≤
        weight v * (mass n v : ℝ) +
          ∑ j : Fin r, coeff n v j * (m k : ℝ)⁻¹ ^ (j.val + 1)) :
    0 < c / (2 * ((T b).index : ℝ)) ∧
      ∀ᶠ j in atTop, c / (2 * ((T b).index : ℝ)) * (T j).index ≤ volume j := by
  refine original_tower_volume T anti b finiteIndex mass weight volume hc small ?_
  filter_upwards [hs, upper, hilbert] with n hn hu hh
  exact tower_restriction_loss hm (data n) scale positive hn hu weight (mass n) (coeff n) hh

end Q473Plus.Cad

