import TowerVol24PeakBase
open Filter Topology Module
namespace Q473Plus.Cad
theorem volume_shared_normalization {m : ℕ → ℕ} (hm : Tendsto m atTop atTop)
    (r : ℕ) {c : ℝ} (hc : 0 < c)
    (G : ℕ → Type) [∀ k, AddCommGroup (G k)] [∀ k, Module ℂ (G k)]
    [∀ k, FiniteDimensional ℂ (G k)]
    (upperSpace : ℕ → Type) [∀ k, AddCommGroup (upperSpace k)]
    [∀ k, Module ℂ (upperSpace k)] [∀ k, FiniteDimensional ℂ (upperSpace k)]
    (embed : ∀ᶠ k in atTop, ∃ f : G k →ₗ[ℂ] upperSpace k, Function.Injective f)
    (poly : Polynomial ℝ) (polyDegree : poly.natDegree ≤ r + 1)
    (hilbert : ∀ᶠ k in atTop, (finrank ℂ (upperSpace k) : ℝ) = poly.eval (m k : ℝ))
    (big : ∀ N : ℕ, ∃ k ≥ N, c ≤ ((r+1).factorial : ℝ) / (m k : ℝ)^(r+1) *
      finrank ℂ (G k)) :
    ∃ a : ℝ, 0 < a ∧ ∃ ψ : ℕ → ℕ, Tendsto ψ atTop atTop ∧
      Tendsto (fun k => ((r+1).factorial : ℝ) / (m (ψ k) : ℝ)^(r+1) *
        finrank ℂ (G (ψ k))) atTop (𝓝 (2 * a)) := by
  obtain ⟨u, hu, ψ, hψ, hmain⟩ := tower_vol24_peak_hilbert hm (r := r)
    G upperSpace embed poly polyDegree hilbert hc big
  refine ⟨u / 2, half_pos hu, ψ, hψ.tendsto_atTop, ?_⟩
  rw [show 2 * (u / 2) = u by ring]
  exact hmain
#print axioms volume_shared_normalization
end Q473Plus.Cad
