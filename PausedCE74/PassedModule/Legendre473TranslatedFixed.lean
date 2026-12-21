import Legendre473ActualPairVariety

namespace Q473.Legendre473
open Q473Plus.Lie
open scoped Classical

theorem translated_fixed_iff {K : Type} [Field K] [Algebra ℚ K] [CharZero K]
    (p : FinitePoint K) :
    FinitePoint.flip p = p ↔ (2 : ℕ) • pointEquiv K (some p) = 0 := by
  rw [two_nsmul, ← eq_neg_iff_add_eq_zero, ← actual_point_flip K p,
    (pointEquiv K).injective.eq_iff, Option.some.injEq, eq_comm]

end Q473.Legendre473