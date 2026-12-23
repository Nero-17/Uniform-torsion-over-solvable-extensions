import Mathlib

theorem s05_geo_conditional {G H : Type*} [Group G] [Fintype G] [Group H]
    (r g d relative absolute : ℕ) (hr : r ≤ 4 * g ^ 2)
    (red : G →* H) (entries : H → Fin r → Fin r → Fin 3)
    (faithful : Function.Injective entries)
    (torsionFree : ∀ x : G, red x = 1 → ∀ n : ℕ, 0 < n → x ^ n = 1 → x = 1)
    (fixedField : relative ≤ Fintype.card G)
    (tower : absolute = d * relative) :
    Function.Injective red ∧ Fintype.card G ≤ 3 ^ (r ^ 2) ∧
      absolute ≤ d * 3 ^ ((4 * g ^ 2) ^ 2) := by
  have inj : Function.Injective red := by
    intro x y h
    apply inv_mul_eq_one.mp
    apply torsionFree (x⁻¹ * y) _ (Fintype.card G) Fintype.card_pos
    · simpa only [Nat.card_eq_fintype_card] using (pow_card_eq_one' (x := x⁻¹ * y))
    · rw [map_mul, map_inv, h, inv_mul_cancel]
  have bound : Fintype.card G ≤ 3 ^ (r ^ 2) := by
    have hc := Fintype.card_le_of_injective (entries ∘ red) (faithful.comp inj)
    simpa only [Fintype.card_fun, Fintype.card_fin, ← pow_mul, pow_two] using hc
  refine ⟨inj, bound, ?_⟩
  rw [tower]
  apply Nat.mul_le_mul_left
  exact (fixedField.trans bound).trans
    (Nat.pow_le_pow_right (by decide) (Nat.pow_le_pow_left hr 2))
