import Mathlib

namespace Q473Plus.Lie.Nearby
open Matrix

/-- A pivot of the primitive vector recovers integral multipliers after
dividing the chosen block by its least-valuation entry. -/
theorem normalized_block_along_actual {O I : Type} [CommRing O] [IsDomain O]
    (p t : O) (n b : ℕ) (hb : b ≤ n) (ht : t ≠ 0) (hd : t ∣ p ^ b)
    (w c : I → O) (i : I) (hi : IsUnit (w i))
    (X : Matrix I I O)
    (close : ∀ k j, p ^ n ∣ t * X k j - w k * c j) :
    ∃ u : I → O, ∀ k j, p ^ (n-b) ∣ X k j - vecMulVec w u k j := by
  obtain ⟨a, ha⟩ := hi
  refine ⟨fun j => (↑(a⁻¹) : O) * X i j, ?_⟩
  intro k j
  have h : p ^ n ∣ t * (X k j - w k * ((↑(a⁻¹) : O) * X i j)) := by
    have h₁ := dvd_sub (close k j)
      (dvd_mul_of_dvd_right (close i j) (w k * (↑(a⁻¹) : O)))
    have hu : (↑(a⁻¹) : O) * w i = 1 := by rw [← ha, Units.inv_mul]
    convert h₁ using 1
    linear_combination -w k * c j * hu
  have h₂ : t * p ^ (n-b) ∣ p ^ n := by
    calc
      t * p ^ (n-b) ∣ p ^ b * p ^ (n-b) := mul_dvd_mul_right hd _
      _ = p ^ n := by rw [← pow_add, Nat.add_sub_of_le hb]
  exact (mul_dvd_mul_iff_left ht).mp (h₂.trans h)

theorem normalized_block_excluded_actual {O I : Type} [CommRing O] [IsDomain O]
    (p t : O) (n b : ℕ) (hb : b ≤ n) (ht : t ≠ 0) (hd : t ∣ p ^ b)
    (w c : I → O) (i : I) (hi : IsUnit (w i))
    (X : Matrix I I O) (k j : I) (pivot : t * X k j = t)
    (close : ∀ r s, p ^ n ∣ t * X r s - w r * c s)
    (exclude : (∃ r s, IsUnit (X r s)) → ∀ u : I → O,
      ¬ ∀ r s, p ^ (n-b) ∣ X r s - vecMulVec w u r s) : False := by
  obtain ⟨u,hu⟩ := normalized_block_along_actual p t n b hb ht hd w c i hi X close
  have hx : X k j = 1 := mul_left_cancel₀ ht (pivot.trans (mul_one t).symm)
  exact exclude ⟨k,j,hx.symm ▸ isUnit_one⟩ u hu

end Q473Plus.Lie.Nearby

