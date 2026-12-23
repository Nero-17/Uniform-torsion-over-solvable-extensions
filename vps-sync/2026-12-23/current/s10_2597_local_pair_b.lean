import Mathlib

open Filter Topology

namespace Q473.CE74

theorem simultaneous_subsequence_2597 {ι : Type*} (base : ℕ → ℝ)
    (sub : ℕ → ℕ) (hsub : StrictMono sub) (c : ℝ)
    (hc : Tendsto (base ∘ sub) atTop (𝓝 c))
    (degree : ι → ℝ) (level lower upper : ι → ℕ → ℝ)
    (hl : ∀ i, Tendsto (lower i) atTop (𝓝 0))
    (hu : ∀ i, Tendsto (upper i) atTop (𝓝 0))
    (bounds : ∀ i, ∀ᶠ m in atTop,
      degree i * base m - lower i m ≤ level i m ∧
      level i m ≤ degree i * base m + upper i m) :
    ∀ i, Tendsto (level i ∘ sub) atTop (𝓝 (degree i * c)) := by
  intro i
  have hd := hc.const_mul (degree i)
  have lo := hd.sub ((hl i).comp hsub.tendsto_atTop)
  have hi := hd.add ((hu i).comp hsub.tendsto_atTop)
  rw [sub_zero] at lo
  rw [add_zero] at hi
  have hb := hsub.tendsto_atTop.eventually (bounds i)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' lo hi
    (hb.mono fun _ h => h.1) (hb.mono fun _ h => h.2)

end Q473.CE74
