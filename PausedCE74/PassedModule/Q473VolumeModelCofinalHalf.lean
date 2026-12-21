import Q473VolumeModelFiniteLoss
open Filter Topology
namespace Q473Plus.Cad
theorem volume_model_cofinal_half {J : Type} [Fintype J]
    (d : ℕ → ℕ) (r cL : ℝ) (I : J → ℝ) (ρ : ℕ → J → ℝ) (V : ℕ → ℝ)
    (hd : ∀ n, 0 < d n) (hc : 0 < cL)
    (mass : ∀ i, Tendsto (fun n => ρ n i / (d n : ℝ)) atTop (𝓝 0))
    (lower : ∀ n, (d n : ℝ) * cL - r * (∑ i, I i * ρ n i) ≤ V n)
    (φ : ℕ → ℕ) (hφ : Tendsto φ atTop atTop) :
    ∀ᶠ n in atTop, cL / 2 ≤ V (φ n) / (d (φ n) : ℝ) := by
  have he := (volume_model_finite_loss d r I ρ mass).eventually (gt_mem_nhds (half_pos hc))
  filter_upwards [hφ.eventually he] with n hn
  have hd' : (0 : ℝ) < d (φ n) := by exact_mod_cast hd (φ n)
  have h := (div_lt_iff₀ hd').mp hn
  apply (le_div_iff₀ hd').mpr
  linarith only [h, lower (φ n)]
#print axioms volume_model_cofinal_half
end Q473Plus.Cad
