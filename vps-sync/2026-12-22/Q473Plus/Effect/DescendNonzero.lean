import Mathlib
namespace Q473Plus.Effect.RelativeConstants

theorem descend_branch_nonzero {R T : Type} [CommRing R] [CommRing T] [IsDomain T]
    (r : R) [Algebra (Localization.Away r) T]
    [Algebra.IsAlgebraic (Localization.Away r) T] (a : T) (ha : a ≠ 0) :
    ∃ u : R, u ≠ 0 ∧ a ∣ algebraMap (Localization.Away r) T
      (algebraMap R (Localization.Away r) u) := by
  let A := Localization.Away r
  obtain ⟨b,hb,hd⟩ := (Algebra.IsAlgebraic.isAlgebraic (R := A) a).exists_ne_zero_dvd
    (mem_nonZeroDivisors_of_ne_zero ha)
  obtain ⟨⟨u,d⟩,he⟩ := IsLocalization.surj (Submonoid.powers r) b
  change b * algebraMap R A d.val = algebraMap R A u at he
  refine ⟨u,?_,?_⟩
  · intro h
    rw [h,map_zero] at he
    apply hb
    obtain ⟨v,hv⟩ := (IsLocalization.map_units A d).exists_right_inv
    calc
      b = b * (algebraMap R A d.val * v) := by rw [hv,mul_one]
      _ = 0 := by rw [← mul_assoc,he,zero_mul]
  · change a ∣ algebraMap A T (algebraMap R A u)
    rw [← he,map_mul]
    exact dvd_mul_of_dvd_left hd _
#print axioms descend_branch_nonzero
end Q473Plus.Effect.RelativeConstants
