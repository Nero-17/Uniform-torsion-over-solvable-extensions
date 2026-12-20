import TowerVol24DVR
import TowerVol24Limit
import TowerAtlasSubsequence
open Filter Topology Module Q473Plus.Volume Q473Plus.Volume.Cartier
namespace Q473Plus.Cad

theorem tower_vol24_dvr_limit {ι J : Type} [Fintype J]
    {C : ℕ → J → Type} (marked : ∀ n i, Finset (C n i))
    (e deg : ∀ n i, C n i → ℕ)
    (d : ℕ → ℕ) (hd : ∀ n, 0 < d n)
    (small : ∀ i, Tendsto (fun n =>
      ((∑ x ∈ marked n i, e n i x * deg n i x : ℕ) : ℝ) / (d n : ℝ)) atTop (𝓝 0))
    {r : ℕ} {m : ℕ → ℕ} (hm : Tendsto m atTop atTop)
    {X : ℕ → ∀ k, Resolution ι (m k)}
    {W : ℕ → Type} [∀ n, Field (W n)] [∀ n, Algebra ℂ (W n)]
    {v : ℕ → ℝ} (charts : ∀ n, RegularSectionCharts r m (X n) (W n) (v n))
    (upper : ∀ n, ∀ t : ℝ, v n < t → ∀ᶠ k in atTop,
      ((r+1).factorial : ℝ) / (m k : ℝ)^(r+1) * finrank ℂ (X n k).regular ≤ t)
    (H : ℕ → ℕ → ℕ) (B : ℕ → ℕ → J → ℕ)
    (cost : ∀ n, ∀ᶠ k in atTop,
      H n k ≤ finrank ℂ (X n k).regular + m k * ∑ i, B n k i)
    (p : ℕ → J → Polynomial ℝ) (degree : ∀ n i, (p n i).natDegree ≤ r)
    (hilbert : ∀ n i, ∀ᶠ k in atTop, (B n k i : ℝ) = (p n i).eval (m k : ℝ))
    (base : ℝ) (positive : 0 < base) (weight : J → ℝ)
    (growth : ∀ n t, t < (d n : ℝ) * base → ∀ N : ℕ, ∃ k ≥ N,
      t < ((r+1).factorial : ℝ) / (m k : ℝ)^(r+1) * H n k)
    (coefficient : ∀ n i, ((r+1).factorial : ℝ) * (p n i).coeff r = weight i *
      ((∑ x ∈ marked n i, e n i x * deg n i x : ℕ) : ℝ)) :
    0 < liminf (fun n => ENNReal.ofReal
      (sInf {t : ℝ | ∀ᶠ k in atTop,
        ((r+1).factorial : ℝ) / (m k : ℝ)^(r+1) * finrank ℂ (X n k).regular ≤ t} /
        (d n : ℝ))) atTop := by
  refine tower_vol24_limit charts upper d (half_pos positive) ?_
  refine tower_dvr_mass_lower marked e deg d hd small hm p r degree
    (fun n k => ((r+1).factorial : ℝ) / (m k : ℝ)^(r+1) * finrank ℂ (X n k).regular)
    (fun n k => ((r+1).factorial : ℝ) / (m k : ℝ)^(r+1) * H n k)
    (fun n k => ∑ i, ((r+1).factorial : ℝ) * ((B n k i : ℝ) / (m k : ℝ)^r))
    v base ((r+1).factorial : ℝ) positive weight upper ?_ growth ?_ coefficient
  · intro n
    filter_upwards [cost n, hm.eventually (eventually_gt_atTop 0)] with k hk hmk
    exact tower_normalized_cost r (m k) (H n k) (finrank ℂ (X n k).regular) (B n k) hmk hk
  · intro n
    filter_upwards [Filter.eventually_all.mpr (hilbert n)] with k hk
    exact le_of_eq (Finset.sum_congr rfl fun i _ => by rw [hk i])

#print axioms tower_vol24_dvr_limit
end Q473Plus.Cad
