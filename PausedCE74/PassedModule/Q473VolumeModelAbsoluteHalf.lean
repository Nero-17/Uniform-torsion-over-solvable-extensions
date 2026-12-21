import Q473VolumeModelCofinalHalf
open Filter Topology
namespace Q473Plus.Cad
theorem volume_model_absolute_half {Δ : Type} [Group Δ]
    (tower : ℕ → Subgroup Δ) (down : Antitone tower) (b : ℕ)
    (hb : 0 < (tower b).index) (V : ℕ → ℝ) (cL : ℝ)
    (φ : ℕ → ℕ) (hφ : Tendsto φ atTop atTop)
    (lower : ∀ᶠ k in atTop, cL / 2 ≤
      V (φ k) / (((tower (φ k)).comap (tower b).subtype).index : ℝ)) :
    ∀ᶠ k in atTop, cL / (2 * ((tower b).index : ℝ)) ≤
      V (φ k) / ((tower (φ k)).index : ℝ) := by
  have hb' : (0 : ℝ) < (tower b).index := by exact_mod_cast hb
  filter_upwards [lower, hφ.eventually (eventually_ge_atTop b)] with k hk hge
  have eq : (tower (φ k)).index =
      ((tower (φ k)).comap (tower b).subtype).index * (tower b).index :=
    (Subgroup.relIndex_mul_index (down hge)).symm
  rw [eq, Nat.cast_mul]
  have h := div_le_div_of_nonneg_right hk hb'.le
  simp only [div_eq_mul_inv, mul_inv_rev] at h ⊢
  convert h using 1 <;> ring
#print axioms volume_model_absolute_half
end Q473Plus.Cad
