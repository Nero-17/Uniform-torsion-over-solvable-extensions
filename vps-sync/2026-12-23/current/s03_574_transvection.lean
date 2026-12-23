import Mathlib

namespace Q473.Transvection574
open Matrix
variable {n : ℕ} (ℓ : ℕ) [Fact ℓ.Prime] (i j : Fin n)

abbrev Mat (n ℓ : ℕ) [Fact ℓ.Prime] := Matrix (Fin n) (Fin n) (PadicInt ℓ)

noncomputable def transvection (h : i ≠ j) : (Mat n ℓ)ˣ where
  val := 1 + single i j 1
  inv := 1 - single i j 1
  val_inv := by
    rw [add_mul, one_mul, mul_sub, mul_one, single_mul_single_of_ne _ _ _ _ h.symm]
    abel
  inv_val := by
    rw [sub_mul, one_mul, mul_add, mul_one, single_mul_single_of_ne _ _ _ _ h.symm]
    abel

theorem inverse_transpose (h : i ≠ j) :
    (((transvection ℓ i j h)⁻¹).val)ᵀ = 1 - single j i 1 := by
  change ((1 : Mat n ℓ) - single i j 1)ᵀ = _
  rw [transpose_sub, transpose_one, transpose_single]

noncomputable def reduce : Mat n ℓ →+* Matrix (Fin n) (Fin n) (ZMod ℓ) :=
  (PadicInt.toZMod (p := ℓ)).mapMatrix

theorem reduce_single :
    reduce ℓ (single i j 1) = single i j 1 := by
  change (single i j (1 : PadicInt ℓ)).map (PadicInt.toZMod (p := ℓ)) = _
  rw [map_single, map_one]

theorem shear (h : i ≠ j) (x y : Fin n → ZMod ℓ) (t : Fin n) :
    (reduce ℓ (transvection ℓ i j h).val *ᵥ x) t =
      x t + (if t = i then x j else 0) ∧
    (reduce ℓ (((transvection ℓ i j h)⁻¹).val)ᵀ *ᵥ y) t =
      y t - (if t = j then y i else 0) := by
  constructor
  · change (reduce ℓ (1 + single i j 1) *ᵥ x) t = _
    rw [map_add, map_one, reduce_single, add_mulVec, one_mulVec, single_mulVec]
    by_cases ht : t = i <;> simp [ht]
  · rw [inverse_transpose, map_sub, map_one, reduce_single, sub_mulVec, one_mulVec, single_mulVec]
    by_cases ht : t = j <;> simp [ht]

end Q473.Transvection574
