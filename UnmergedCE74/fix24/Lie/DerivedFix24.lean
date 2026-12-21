import Mathlib

namespace Q473Plus.Lie.Grid.Model
open Matrix

variable {p d k : ℕ} [Fact p.Prime] {G Γ : Type*} [Group G] [Group Γ]

theorem derived_image_fixed24
    (τ : G →* (Matrix (Fin d) (Fin d) ℤ_[p])ˣ) (H : Subgroup G)
    (D : Subgroup (Matrix (Fin d) (Fin d) ℤ_[p])ˣ) (cover : D ≤ H.map τ)
    (v : Fin d → ℤ_[p])
    (fixed : ∀ a : H, (τ a.val).val.map (PadicInt.toZModPow k) *ᵥ
      (fun j => PadicInt.toZModPow k (v j)) = (fun j => PadicInt.toZModPow k (v j))) :
    ∀ u ∈ D, ∀ j, (p : ℤ_[p]) ^ k ∣ (u.val *ᵥ v - v) j := by
  intro u hu j
  obtain ⟨a, ha, rfl⟩ := cover hu
  rw [Pi.sub_apply, ← Ideal.mem_span_singleton, ← PadicInt.ker_toZModPow,
    RingHom.mem_ker, map_sub, sub_eq_zero]
  simpa only [Matrix.mulVec, dotProduct, map_sum, map_mul, Matrix.map_apply]
    using congrFun (fixed ⟨a, ha⟩) j

theorem derived_layer_fixed24
    (τ : G →* (Matrix (Fin d) (Fin d) ℤ_[p])ˣ) (H : Subgroup G)
    (σ : Γ →* (Matrix (Fin d) (Fin d) ℤ_[p])ˣ) (Dg : ℕ → Subgroup Γ) (h : ℕ)
    (cover : (Dg h).map σ ≤ H.map τ) (v : Fin d → ℤ_[p])
    (fixed : ∀ a : H, (τ a.val).val.map (PadicInt.toZModPow k) *ᵥ
      (fun j => PadicInt.toZModPow k (v j)) = (fun j => PadicInt.toZModPow k (v j))) :
    ∀ g ∈ Dg h, ∀ j, (p : ℤ_[p]) ^ k ∣ ((σ g).val *ᵥ v - v) j := by
  intro g hg
  exact derived_image_fixed24 τ H _ cover v fixed (σ g) ⟨g, hg, rfl⟩

end Q473Plus.Lie.Grid.Model
