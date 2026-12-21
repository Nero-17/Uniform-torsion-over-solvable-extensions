import Q473VolumeKernelPeakLower
import Q473VolumeAllDegreesHalf
open Filter Module Topology Q473Plus.Volume Q473Plus.Volume.Cartier

namespace Q473Plus.Cad

theorem volume_kernel_all_degrees_half {ι : Type}
    (A R : ℕ → ℕ → Type)
    [∀ n k, AddCommGroup (A n k)] [∀ n k, Module ℂ (A n k)]
    [∀ n k, FiniteDimensional ℂ (A n k)]
    [∀ n k, AddCommGroup (R n k)] [∀ n k, Module ℂ (R n k)]
    (f : ∀ n k, A n k →ₗ[ℂ] R n k)
    (r : ℕ) (m φ : ℕ → ℕ) (hm : Tendsto m atTop atTop) (hφ : Tendsto φ atTop atTop)
    {D : ℕ → Type} [∀ n, Fintype (D n)] [∀ n, Nonempty (D n)]
    (Y : ℕ → ∀ j, Resolution ι j)
    (extension : ∀ n k, LinearMap.ker (f n k) →ₗ[ℂ] (Y n (m k)).regular)
    (inj : ∀ n k, Function.Injective (extension n k))
    (c : ℝ) (hc : 0 < c)
    (peak : ∀ n, ∀ ε : ℝ, 0 < ε → ∀ᶠ k in atTop,
      c - ε < ((r+1).factorial : ℝ) / (m (φ k) : ℝ)^(r+1) *
        finrank ℂ (A n (φ k)) / Fintype.card (D n))
    (loss : ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ᶠ k in atTop,
      ((r+1).factorial : ℝ) / (m k : ℝ)^(r+1) *
        finrank ℂ (LinearMap.range (f n k)) / Fintype.card (D n) < ε) :
    0 < c / 2 ∧ ∀ᶠ n in atTop, ENNReal.ofReal (c / 2) ≤
      limsup (fun j : ℕ => ENNReal.ofReal
        (((r+1).factorial : ℝ) / (j : ℝ)^(r+1) *
          finrank ℂ (Y n j).regular / Fintype.card (D n))) atTop := by
  have h := volume_kernel_lower_on_peak A R (fun n k => ↥(Y n (m k)).regular)
    f extension inj r m (fun n => Fintype.card (D n)) φ hφ c peak loss
  refine ⟨half_pos hc, ?_⟩
  filter_upwards [h (c / 2) (half_pos hc)] with n hn
  by_contra! hlt
  have ev := (hm.comp hφ).eventually (eventually_lt_of_limsup_lt hlt)
  obtain ⟨k,hk,hu⟩ := (hn.and ev).exists
  rw [show c - c / 2 = c / 2 by ring] at hk
  exact hu.not_ge (ENNReal.ofReal_le_ofReal hk.le)

#print axioms volume_kernel_all_degrees_half
end Q473Plus.Cad
