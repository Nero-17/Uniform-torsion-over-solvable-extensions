import Mathlib

namespace Q473.Signed1623
open Matrix
variable {n : Type} [Fintype n] [DecidableEq n]
abbrev Mat (n : Type) := Matrix n n ℤ

def back (A : Mat n) : Mat n :=
  if 0 ≤ A.det then A.adjugate else -A.adjugate

theorem composites (A : Mat n) :
    back A * A = |A.det| • (1 : Mat n) ∧ A * back A = |A.det| • (1 : Mat n) := by
  by_cases h : 0 ≤ A.det
  · simp only [back, if_pos h, abs_of_nonneg h, adjugate_mul, mul_adjugate, and_self]
  · simp only [back, if_neg h, abs_of_neg (lt_of_not_ge h), neg_mul, mul_neg,
      adjugate_mul, mul_adjugate, neg_smul, and_self]

def liftQ : Mat n →+* Matrix n n ℚ := (Int.castRingHom ℚ).mapMatrix

theorem rational (A : Mat n) (ha : A.det ≠ 0) :
    liftQ (back A) = |A.det| • (liftQ A)⁻¹ := by
  have hu : IsUnit (liftQ A).det := by
    unfold liftQ
    rw [← RingHom.map_det]
    change IsUnit (A.det : ℚ)
    exact isUnit_iff_ne_zero.mpr (by exact_mod_cast ha)
  have hc := congrArg (liftQ (n := n)) (composites A).1
  rw [map_mul, map_zsmul, map_one] at hc
  calc
    liftQ (back A) = liftQ (back A) * liftQ A * (liftQ A)⁻¹ :=
      ((liftQ A).mul_nonsing_inv_cancel_right (liftQ (back A)) hu).symm
    _ = _ := by rw [hc, smul_mul_assoc, one_mul]

theorem reflectQ {X Y : Mat n} (h : liftQ X = liftQ Y) : X = Y := by
  ext i j
  have he := congrArg (fun m : Matrix n n ℚ => m i j) h
  change (X i j : ℚ) = (Y i j : ℚ) at he
  exact_mod_cast he

theorem reverse_action {A X Y : Mat n} (ha : A.det ≠ 0) (h : A * X = Y * A) :
    back A * Y = X * back A := by
  apply reflectQ
  have hu : IsUnit (liftQ A).det := by
    unfold liftQ
    rw [← RingHom.map_det]
    change IsUnit (A.det : ℚ)
    exact isUnit_iff_ne_zero.mpr (by exact_mod_cast ha)
  have he := congrArg (liftQ (n := n)) h
  rw [map_mul, map_mul] at he
  rw [map_mul, map_mul, rational A ha, smul_mul_assoc, mul_smul_comm]
  congr 1
  calc
    (liftQ A)⁻¹ * liftQ Y =
        (liftQ A)⁻¹ * (liftQ Y * liftQ A * (liftQ A)⁻¹) := by
          rw [Matrix.mul_nonsing_inv_cancel_right _ _ hu]
    _ = liftQ X * (liftQ A)⁻¹ := by
      rw [← he, ← mul_assoc, Matrix.nonsing_inv_mul_cancel_left _ _ hu]

theorem transport {A X Y U U' V V' : Mat n}
    (h : A * X = Y * A) (hu : U' * U = 1) (hv : V' * V = 1) :
    (V * A * U') * (U * X * U') = (V * Y * V') * (V * A * U') := by
  calc
    _ = V * A * (U' * U) * X * U' := by simp only [mul_assoc]
    _ = V * Y * (V' * V) * A * U' := by
      rw [hu, hv, mul_one, mul_one, mul_assoc V A X, h, ← mul_assoc V Y A]
    _ = _ := by simp only [mul_assoc]

end Q473.Signed1623
