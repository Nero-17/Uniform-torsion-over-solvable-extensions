import Legendre473TranslatePoint

noncomputable section
namespace Q473.Legendre473
open Q473Plus.Lie
open scoped Classical
variable {K : Type} [Field K] [Algebra ℚ K] [CharZero K]

def rationalTwoRoot (x : K) (hx : x = 0 ∨ x = 1 ∨ x = 3) : FinitePoint K :=
  ⟨(x, 0), by
    change (0 : K)^2 = x^3 - 4*x^2 + 3*x
    rcases hx with rfl | rfl | rfl <;> ring⟩

theorem rationalTwoRoot_double (x : K) (hx : x = 0 ∨ x = 1 ∨ x = 3) :
    pointEquiv K (some (rationalTwoRoot x hx)) +
    pointEquiv K (some (rationalTwoRoot x hx)) = 0 := by
  have he : FinitePoint.flip (rationalTwoRoot x hx) = rationalTwoRoot x hx :=
    Subtype.ext (Prod.ext rfl (neg_zero : -(0 : K) = 0))
  have hn := actual_point_flip K (rationalTwoRoot x hx)
  rw [he] at hn
  exact eq_neg_iff_add_eq_zero.mp hn

theorem rationalTwoRoot_ne_zero (x : K) (hx : x = 0 ∨ x = 1 ∨ x = 3) :
    pointEquiv K (some (rationalTwoRoot x hx)) ≠ 0 := by
  change pointEquiv K (some (rationalTwoRoot x hx)) ≠ pointEquiv K none
  intro he
  cases (pointEquiv K).injective he

theorem rationalTwoRoot_ne (x y : K) (hx : x = 0 ∨ x = 1 ∨ x = 3)
    (hy : y = 0 ∨ y = 1 ∨ y = 3) (hne : x ≠ y) :
    pointEquiv K (some (rationalTwoRoot x hx)) ≠
      pointEquiv K (some (rationalTwoRoot y hy)) := by
  intro he
  exact hne (congrArg (fun p : FinitePoint K => p.val.1)
    (Option.some.inj ((pointEquiv K).injective he)))

theorem three_rational_two_inputs :
    ∃ p q r : FinitePoint ℚ,
      p.val = (0,0) ∧ q.val = (1,0) ∧ r.val = (3,0) ∧
      p ≠ q ∧ p ≠ r ∧ q ≠ r ∧
      ∀ t : FinitePoint ℚ, t = p ∨ t = q ∨ t = r →
        pointEquiv ℚ (some t) ≠ 0 ∧
        pointEquiv ℚ (some t) + pointEquiv ℚ (some t) = 0 := by
  refine ⟨rationalTwoRoot 0 (.inl rfl), rationalTwoRoot 1 (.inr (.inl rfl)),
    rationalTwoRoot 3 (.inr (.inr rfl)), rfl, rfl, rfl, ?_, ?_, ?_, ?_⟩
  · intro he
    have hx := congrArg (fun p : FinitePoint ℚ => p.val.1) he
    norm_num [rationalTwoRoot] at hx
  · intro he
    have hx := congrArg (fun p : FinitePoint ℚ => p.val.1) he
    norm_num [rationalTwoRoot] at hx
  · intro he
    have hx := congrArg (fun p : FinitePoint ℚ => p.val.1) he
    norm_num [rationalTwoRoot] at hx
  · intro t ht
    rcases ht with ht | ht | ht
    · rw [ht]
      exact ⟨rationalTwoRoot_ne_zero 0 (.inl rfl), rationalTwoRoot_double (K := ℚ) 0 (.inl rfl)⟩
    · rw [ht]
      exact ⟨rationalTwoRoot_ne_zero 1 (.inr (.inl rfl)), rationalTwoRoot_double (K := ℚ) 1 (.inr (.inl rfl))⟩
    · rw [ht]
      exact ⟨rationalTwoRoot_ne_zero 3 (.inr (.inr rfl)), rationalTwoRoot_double (K := ℚ) 3 (.inr (.inr rfl))⟩

end Q473.Legendre473
