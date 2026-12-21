import Legendre473InversePrincipalCover

noncomputable section
namespace Q473.Legendre473

theorem finite_four_opens {L : Type} [Field L] [Algebra ℚ L] [CharZero L]
    (p q : Chart false →ₐ[ℚ] L) :
    let a := p (x false)
    let b := q (x false)
    let c := p (y false)
    let d := q (y false)
    (∃ j : L, (b-a)*j = 1) ∨
    (∃ j : L, (c+d)*j = 1) ∨
    (∃ k e : L, (d-c)*k = 1 ∧ (b-a)*k = 0 ∧
      (1 + (4-a-b)*((b-a)*k)^2)*e = 1 ∧
      ((d-c)^2 + (4-a-b)*(b-a)^2)*(e*k^2) = 1) ∨
    (∃ k e : L, cubicDifference a b*k = 1 ∧ (c+d)*k = 0 ∧
      (1 + (4-a-b)*((c+d)*k)^2)*e = 1 ∧
      ((cubicDifference a b)^2 + (4-a-b)*(c+d)^2)*(e*k^2) = 1) := by
  intro a b c d
  by_cases hx : b-a = 0
  · right
    by_cases hy : c+d = 0
    · right
      have hd : d = -c := by
        apply add_eq_zero_iff_eq_neg.mp
        rw [add_comm, hy]
      rcases inverse_denominator_ne a b c d (finite_relation p)
          (sub_eq_zero.mp hx) hd with h | h
      · left
        refine ⟨(d-c)⁻¹, 1, mul_inv_cancel₀ h, by simp [hx], by simp [hx], ?_⟩
        simpa only [hx, zero_pow (by decide : 2 ≠ 0), mul_zero, add_zero, one_mul,
          ← mul_pow, mul_inv_cancel₀ h, one_pow] using
          (show (1 : L) = 1 from rfl)
      · right
        refine ⟨(cubicDifference a b)⁻¹, 1, mul_inv_cancel₀ h,
          by simp [hy], by simp [hy], ?_⟩
        simp only [hy, zero_pow (by decide : 2 ≠ 0), mul_zero, add_zero, one_mul,
          ← mul_pow, mul_inv_cancel₀ h, one_pow]
    · exact Or.inl ⟨(c+d)⁻¹, mul_inv_cancel₀ hy⟩
  · exact Or.inl ⟨(b-a)⁻¹, mul_inv_cancel₀ hx⟩

end Q473.Legendre473
