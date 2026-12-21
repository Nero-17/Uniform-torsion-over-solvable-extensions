import DerivedFix24

namespace Q473Plus.Lie.Grid.Model
open Matrix

theorem finite_difference_drop24 {p d k r n : ℕ} [Fact p.Prime]
    {G : Type*} [Group G] (τ : G →* (Matrix (Fin d) (Fin d) ℤ_[p])ˣ)
    (H : Subgroup G) (D : Subgroup (Matrix (Fin d) (Fin d) ℤ_[p])ˣ)
    (cover : D ≤ H.map τ) (x : Fin d → ℤ_[p])
    (fixed : ∀ a : H, (τ a.val).val.map (PadicInt.toZModPow k) *ᵥ
      (fun j => PadicInt.toZModPow k (x j)) = (fun j => PadicInt.toZModPow k (x j)))
    (u : (Matrix (Fin d) (Fin d) ℤ_[p])ˣ) (hu : u ∈ D)
    (A : Matrix (Fin d) (Fin d) ℤ_[p])
    (diff : u.val - 1 = (p : ℤ_[p]) ^ r • A) (depth : r + n ≤ k) :
    ∀ j, (p : ℤ_[p]) ^ n ∣ (A *ᵥ x) j := by
  intro j
  have hd := dvd_trans (pow_dvd_pow (p : ℤ_[p]) depth)
    (derived_image_fixed24 τ H D cover x fixed u hu j)
  have he : u.val *ᵥ x - x = (p : ℤ_[p]) ^ r • (A *ᵥ x) := by
    rw [← Matrix.smul_mulVec, ← diff, Matrix.sub_mulVec, Matrix.one_mulVec]
  rw [he, Pi.smul_apply, smul_eq_mul, pow_add] at hd
  have hp : (p : ℤ_[p]) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  obtain ⟨b, hb⟩ := hd
  refine ⟨b, ?_⟩
  apply mul_left_cancel₀ (pow_ne_zero r hp)
  rw [hb, mul_assoc]

end Q473Plus.Lie.Grid.Model
