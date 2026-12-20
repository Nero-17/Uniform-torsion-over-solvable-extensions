import Q473VolumeKernelArbitrary
open Filter Module Topology Q473Plus.Volume Q473Plus.Volume.Cartier

namespace Q473Plus.Cad

theorem volume_kernel_original_degree_liminf {ι : Type}
    (A R : ℕ → ℕ → Type)
    [∀ n k, AddCommGroup (A n k)] [∀ n k, Module ℂ (A n k)]
    [∀ n k, FiniteDimensional ℂ (A n k)]
    [∀ n k, AddCommGroup (R n k)] [∀ n k, Module ℂ (R n k)]
    (f : ∀ n k, A n k →ₗ[ℂ] R n k)
    (r : ℕ) (m φ : ℕ → ℕ) (hm : Tendsto m atTop atTop) (hφ : Tendsto φ atTop atTop)
    (degree : ℕ → ℕ) (positive : ∀ n, 0 < degree n)
    (Y : ℕ → ∀ j, Resolution ι j)
    (extension : ∀ n k, LinearMap.ker (f n k) →ₗ[ℂ] (Y n (m k)).regular)
    (inj : ∀ n k, Function.Injective (extension n k))
    (c : ℝ) (hc : 0 < c)
    (peak : ∀ n, ∀ ε : ℝ, 0 < ε → ∀ᶠ k in atTop,
      c - ε < ((r+1).factorial : ℝ) / (m (φ k) : ℝ)^(r+1) *
        finrank ℂ (A n (φ k)) / degree n)
    (loss : ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ᶠ k in atTop,
      ((r+1).factorial : ℝ) / (m k : ℝ)^(r+1) *
        finrank ℂ (LinearMap.range (f n k)) / degree n < ε) :
    0 < liminf (fun n : ℕ => limsup (fun j : ℕ => ENNReal.ofReal
        (((r+1).factorial : ℝ) / (j : ℝ)^(r+1) *
          finrank ℂ (Y n j).regular / degree n)) atTop) atTop := by
  letI : ∀ n, Nonempty (Fin (degree n)) := fun n => ⟨⟨0, positive n⟩⟩
  simpa only [Fintype.card_fin] using
    (volume_kernel_arbitrary_cover_liminf (D := fun n => Fin (degree n))
      A R f r m φ hm hφ Y extension inj c hc
      (by simpa only [Fintype.card_fin] using peak)
      (by simpa only [Fintype.card_fin] using loss))

#print axioms volume_kernel_original_degree_liminf
end Q473Plus.Cad
