import Kummer473CoordinatePower
import Kummer473LocalizedVariable
import Q473RootRegularCancel

open Polynomial Q473Plus.Volume
open scoped nonZeroDivisors
namespace Q473.Kummer473

theorem localizedCartier116 {A : Type} [CommRing A] [IsDomain A]
    (M : Submonoid A[X]) (hm : ∀ m : M, constantCoeff (m : A[X]) ≠ 0)
    (B : Type) [CommRing B] [Algebra A[X] B] [IsLocalization M B]
    (e n i j : ℕ) (b : B) :
    let t := algebraMap A[X] B X
    (Ideal.span {t}).IsPrime ∧
    Ideal.map (algebraMap A[X] B) ((Ideal.span {(X : A[X]) ^ e}) ^ n) =
      (Ideal.span {t}) ^ (e * n) ∧
    (t ^ i * b ∈ (Ideal.span {t}) ^ (i + j) ↔ b ∈ (Ideal.span {t}) ^ j) := by
  intro t
  have hreg : ∀ z : B, t * z = 0 → z = 0 := by
    intro z hz
    obtain ⟨⟨p, m⟩, hp⟩ := IsLocalization.surj M z
    change z * algebraMap A[X] B (m : A[X]) = algebraMap A[X] B p at hp
    have hn : M ≤ nonZeroDivisors A[X] := by
      intro a ha
      apply mem_nonZeroDivisors_of_ne_zero
      intro h
      exact hm ⟨a, ha⟩ (by change constantCoeff a = 0; rw [h, map_zero])
    have hzero : X * p = (0 : A[X]) := by
      apply IsLocalization.injective B hn
      rw [map_mul, ← hp, ← mul_assoc, map_zero]
      change t * z * _ = 0
      rw [hz, zero_mul]
    have hp0 := (mul_eq_zero.mp hzero).resolve_left X_ne_zero
    rw [hp0, map_zero] at hp
    obtain ⟨u, hu⟩ := IsLocalization.map_units B m
    rw [← hu] at hp
    calc
      z = z * (u : B) * (↑(u⁻¹) : B) := by rw [mul_assoc, Units.mul_inv, mul_one]
      _ = 0 := by rw [hp, zero_mul]
  refine ⟨(localizedVariable473 M hm B).1, ?_, root_regular_power_cancel t hreg i j b⟩
  rw [Ideal.map_pow, coordinateCartierRestriction (algebraMap A[X] B)
    (X ^ e) t e (map_pow _ _ _), pow_mul]
end Q473.Kummer473
