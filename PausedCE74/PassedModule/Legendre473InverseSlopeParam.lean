import Mathlib

noncomputable section
namespace Q473.Legendre473

variable {R : Type} [CommRing R]

def inverseCubicDiff (a b : R) : R :=
  b ^ 2 + a * b + a ^ 2 - 4 * (a + b) + 3

theorem inverseCubicDiff_twoTorsion {K : Type} [Field K] [CharZero K]
    (a : K) (ha : a * (a - 1) * (a - 3) = 0) :
    inverseCubicDiff a a ≠ 0 := by
  rcases mul_eq_zero.mp ha with h | h
  · rcases mul_eq_zero.mp h with h | h
    · rw [h]; norm_num [inverseCubicDiff]
    · rw [sub_eq_zero.mp h]; norm_num [inverseCubicDiff]
  · rw [sub_eq_zero.mp h]; norm_num [inverseCubicDiff]

theorem inverseCubicDiff_identity (a b c d : R)
    (hc : c ^ 2 = a * (a - 1) * (a - 3))
    (hd : d ^ 2 = b * (b - 1) * (b - 3)) :
    (d - c) * (d + c) = (b - a) * inverseCubicDiff a b := by
  unfold inverseCubicDiff
  linear_combination hd - hc

abbrev inverseSlopeRing (a b : R) := Localization.Away (inverseCubicDiff a b)

def inverseSlopeParam (a b c d : R) : inverseSlopeRing a b :=
  algebraMap R (inverseSlopeRing a b) (d + c) *
    IsLocalization.Away.invSelf (S := inverseSlopeRing a b) (inverseCubicDiff a b)

theorem inverseSlopeParam_den (a b c d : R) :
    algebraMap R (inverseSlopeRing a b) (inverseCubicDiff a b) * inverseSlopeParam a b c d =
      algebraMap R (inverseSlopeRing a b) (d + c) := by
  unfold inverseSlopeParam
  rw [mul_left_comm, IsLocalization.Away.mul_invSelf, mul_one]

theorem inverseSlopeParam_relation (a b c d : R)
    (hc : c ^ 2 = a * (a - 1) * (a - 3))
    (hd : d ^ 2 = b * (b - 1) * (b - 3)) :
    algebraMap R (inverseSlopeRing a b) (d - c) * inverseSlopeParam a b c d =
      algebraMap R (inverseSlopeRing a b) (b - a) := by
  unfold inverseSlopeParam
  rw [← mul_assoc, ← map_mul, inverseCubicDiff_identity a b c d hc hd,
    map_mul, mul_assoc, IsLocalization.Away.mul_invSelf, mul_one]

theorem inverseSlopeParam_at_inverse (a c : R) :
    inverseSlopeParam a a c (-c) = 0 := by
  simp [inverseSlopeParam]

end Q473.Legendre473
