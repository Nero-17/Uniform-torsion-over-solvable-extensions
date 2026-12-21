import Legendre473MixedLocalPointAdd

noncomputable section
namespace Q473.Legendre473.MixedOrigin
open Q473Plus.Lie
open scoped Classical
variable {K : Type} [Field K] [Algebra ℚ K] [CharZero K]

theorem mixedBoundaryBothOrders (p : FinitePoint K) (f : Chart true →ₐ[ℚ] K)
    (hd : 1-p.val.1*f (x true) = 0 ∨ 1-f (x true)*p.val.1 = 0) :
    ∃ (k : f (y true)^2 = f (x true)*(1-f (x true))*(1-3*f (x true)))
      (q : FinitePoint K),
      f (x true) ≠ 0 ∧
      infinityPoint (f (x true)) (f (y true)) k = some q ∧
      q.val.1 = p.val.1 ∧ q.val.2 = f (y true)/f (x true)^2 ∧
      (q.val.2 = p.val.2 ∨ q.val.2 = -p.val.2) ∧
      pointEquiv K (some p) + pointEquiv K (infinityPoint (f (x true)) (f (y true)) k) =
        pointEquiv K (some p) + pointEquiv K (some q) ∧
      pointEquiv K (infinityPoint (f (x true)) (f (y true)) k) + pointEquiv K (some p) =
        pointEquiv K (some p) + pointEquiv K (some q) := by
  have ha : 1 = p.val.1*f (x true) := by
    rcases hd with h | h
    · exact sub_eq_zero.mp h
    · rw [mul_comm] at h
      exact sub_eq_zero.mp h
  have hu : f (x true) ≠ 0 := by
    intro h
    rw [h, mul_zero] at ha
    exact one_ne_zero ha
  have k : f (y true)^2 = f (x true)*(1-f (x true))*(1-3*f (x true)) := by
    have he := congrArg f (chart_equation true)
    unfold x y
    simp [equation] at he
    first | exact he | linear_combination he | linear_combination -he
  let q : FinitePoint K := ⟨(1/f (x true), f (y true)/f (x true)^2),
    legendre473_chart_backward _ _ hu k⟩
  have hx : q.val.1 = p.val.1 := (div_eq_iff hu).2 ha
  have eq : infinityPoint (f (x true)) (f (y true)) k = some q := by
    rw [infinityPoint, dif_neg hu] <;> rfl
  have hy : q.val.2^2 = p.val.2^2 := by rw [q.property, p.property, hx]
  refine ⟨k, q, hu, eq, hx, rfl, ?_, ?_, ?_⟩
  · exact sq_eq_sq_iff_eq_or_eq_neg.mp hy
  · rw [eq]
  · rw [eq, add_comm]

end Q473.Legendre473.MixedOrigin
