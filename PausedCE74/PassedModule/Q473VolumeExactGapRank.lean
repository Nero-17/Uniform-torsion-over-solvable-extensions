import Q473VolumeExactGapReal
open Filter Topology Module
namespace Q473Plus.Cad

theorem volume_exact_gap_rank {A B : ℕ → Type}
    [∀ k, AddCommGroup (A k)] [∀ k, Module ℂ (A k)]
    [∀ k, FiniteDimensional ℂ (A k)]
    [∀ k, AddCommGroup (B k)] [∀ k, Module ℂ (B k)]
    (res : ∀ k, A k →ₗ[ℂ] B k) (r : ℕ) (m ψ : ℕ → ℕ)
    (hm : Tendsto m atTop atTop) (hψ : Tendsto ψ atTop atTop)
    (a b : ℝ) (cost f : ℕ → ℝ)
    (hp : Tendsto (fun k => ((r+1).factorial : ℝ) / (m (ψ k) : ℝ)^(r+1) *
      finrank ℂ (A (ψ k))) atTop (𝓝 a))
    (hc : Tendsto cost atTop (𝓝 b))
    (loss : ∀ᶠ k in atTop, ((r+1).factorial : ℝ) / (m k : ℝ)^(r+1) *
      finrank ℂ (LinearMap.range (res k)) ≤ cost k)
    (dim : ∀ k, ((r+1).factorial : ℝ) / (m k : ℝ)^(r+1) *
      finrank ℂ (LinearMap.ker (res k)) ≤ f (m k))
    (hne : {x : ℝ | ∀ᶠ j in atTop, f j ≤ x}.Nonempty) :
    a - b ≤ sInf {x : ℝ | ∀ᶠ j in atTop, f j ≤ x} := by
  refine volume_exact_gap_real_sInf _ _ f (m ∘ ψ) a b hp (hc.comp hψ) (hm.comp hψ) ?_ hne
  filter_upwards [hψ.eventually loss] with k hk
  simp only [Function.comp_apply]
  rw [← (res (ψ k)).finrank_range_add_finrank_ker, Nat.cast_add, mul_add]
  linarith only [hk, dim (ψ k)]
#print axioms volume_exact_gap_rank
end Q473Plus.Cad
