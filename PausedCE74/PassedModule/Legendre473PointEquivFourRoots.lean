import Legendre473RationalTwoRoots

noncomputable section
namespace Q473.Legendre473
open Q473Plus.Lie
open scoped Classical

theorem pointEquiv_double_zero_iff_four {K : Type} [Field K] [Algebra ℚ K] [CharZero K]
    (P : Option (FinitePoint K)) :
    pointEquiv K P + pointEquiv K P = 0 ↔
      pointEquiv K P = 0 ∨
      pointEquiv K P = pointEquiv K (some (rationalTwoRoot (0 : K) (.inl rfl))) ∨
      pointEquiv K P = pointEquiv K (some (rationalTwoRoot (1 : K) (.inr (.inl rfl)))) ∨
      pointEquiv K P = pointEquiv K (some (rationalTwoRoot (3 : K) (.inr (.inr rfl)))) := by
  constructor
  · intro h
    cases P with
    | none => exact Or.inl rfl
    | some p =>
      have he : FinitePoint.flip p = p := by
        apply Option.some.inj
        apply (pointEquiv K).injective
        exact (actual_point_flip K p).trans (eq_neg_iff_add_eq_zero.mpr h).symm
      have hy : -p.val.2 = p.val.2 :=
        congrArg (fun t : FinitePoint K => t.val.2) he
      have hz : p.val.2 = 0 := by
        have ht : (2 : K) * p.val.2 = 0 := by linear_combination -hy
        exact (mul_eq_zero.mp ht).resolve_left (by norm_num)
      have hc : p.val.2 ^ 2 = p.val.1 * (p.val.1 - 1) * (p.val.1 - 3) := by
        rw [p.property]
        ring
      rw [hz, zero_pow (by decide : (2 : ℕ) ≠ 0)] at hc
      have hr := hc.symm
      simp only [mul_eq_zero, sub_eq_zero] at hr
      right
      rcases hr with (h0 | h1) | h3
      · left
        apply congrArg (fun t : FinitePoint K => pointEquiv K (some t))
        apply Subtype.ext
        exact Prod.ext h0 hz
      · right
        left
        apply congrArg (fun t : FinitePoint K => pointEquiv K (some t))
        apply Subtype.ext
        exact Prod.ext h1 hz
      · right
        right
        apply congrArg (fun t : FinitePoint K => pointEquiv K (some t))
        apply Subtype.ext
        exact Prod.ext h3 hz
  · rintro (h | h | h | h)
    · rw [h, zero_add]
    · rw [h]
      exact rationalTwoRoot_double _ _
    · rw [h]
      exact rationalTwoRoot_double _ _
    · rw [h]
      exact rationalTwoRoot_double _ _

end Q473.Legendre473
