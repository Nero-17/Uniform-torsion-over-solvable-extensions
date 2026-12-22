import TowerSubsequence
import TowerGrowthBound
open Filter Topology Module
namespace Q473Plus.Cad

theorem tower_vol24_peak_base {m : ℕ → ℕ} (r : ℕ) (L : ℕ → ℕ)
    (bounded : ∃ M : ℝ, ∀ᶠ k in atTop,
      ((r+1).factorial : ℝ) / (m k : ℝ)^(r+1) * L k ≤ M)
    {c : ℝ} (hc : 0 < c) (big : ∀ N : ℕ, ∃ k ≥ N,
      c ≤ ((r+1).factorial : ℝ) / (m k : ℝ)^(r+1) * L k) :
    ∃ base : ℝ, 0 < base ∧ ∃ sub : ℕ → ℕ, StrictMono sub ∧
      Tendsto (fun j => ((r+1).factorial : ℝ) /
        (m (sub j) : ℝ)^(r+1) * L (sub j)) atTop (𝓝 base) := by
  let a := fun k => ((r+1).factorial : ℝ) / (m k : ℝ)^(r+1) * L k
  let S := {t : ℝ | ∀ᶠ k in atTop, a k ≤ t}
  have ne : S.Nonempty := bounded
  have lower : c ∈ lowerBounds S := by
    intro t ht
    obtain ⟨N, hN⟩ := eventually_atTop.1 (show ∀ᶠ k in atTop, a k ≤ t from ht)
    obtain ⟨k, hk, h⟩ := big N
    exact h.trans (hN k hk)
  refine ⟨sInf S, hc.trans_le (le_csInf ne lower), volume_realizing_subsequence a (sInf S) ?_ ?_⟩
  · intro t ht
    obtain ⟨u, hu, hut⟩ := exists_lt_of_csInf_lt ne ht
    exact (show ∀ᶠ k in atTop, a k ≤ u from hu).mono fun _ h => h.trans hut.le
  · intro t ht N
    by_contra! bad
    have htS : t ∈ S := eventually_atTop.2 ⟨N, bad⟩
    exact ht.not_ge (csInf_le (show BddBelow S from ⟨c, lower⟩) htS)

theorem tower_vol24_peak_hilbert {m : ℕ → ℕ} (hm : Tendsto m atTop atTop)
    {r : ℕ} (V U : ℕ → Type*) [∀ k, AddCommGroup (V k)] [∀ k, Module ℂ (V k)]
    [∀ k, AddCommGroup (U k)] [∀ k, Module ℂ (U k)]
    [∀ k, FiniteDimensional ℂ (U k)]
    (embed : ∀ᶠ k in atTop, ∃ f : V k →ₗ[ℂ] U k, Function.Injective f)
    (p : Polynomial ℝ) (deg : p.natDegree ≤ r + 1)
    (hilb : ∀ᶠ k in atTop, (finrank ℂ (U k) : ℝ) = p.eval (m k : ℝ))
    {c : ℝ} (hc : 0 < c) (big : ∀ N : ℕ, ∃ k ≥ N,
      c ≤ ((r+1).factorial : ℝ) / (m k : ℝ)^(r+1) * finrank ℂ (V k)) :
    ∃ base : ℝ, 0 < base ∧ ∃ sub : ℕ → ℕ, StrictMono sub ∧
      Tendsto (fun j => ((r+1).factorial : ℝ) /
        (m (sub j) : ℝ)^(r+1) * finrank ℂ (V (sub j))) atTop (𝓝 base) := by
  exact tower_vol24_peak_base (m := m) r (fun k => finrank ℂ (V k))
    (tower_hilbert_bound hm V U embed p deg hilb) hc big

#print axioms tower_vol24_peak_hilbert
end Q473Plus.Cad
