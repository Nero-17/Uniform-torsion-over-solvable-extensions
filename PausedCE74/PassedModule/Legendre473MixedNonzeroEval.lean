import Legendre473ActualMixedOrigin

noncomputable section
namespace Q473.Legendre473.MixedOrigin
open MvPolynomial

theorem mixedNonzeroEval {K : Type} [Field K] [Algebra ℚ K]
    (a b u v t : K) (hu : u ≠ 0) (ht : (1-a*u)*t = 1)
    (h : b^2 = a*(a-1)*(a-3)) (k : v^2 = u*(1-u)*(1-3*u)) :
    1/u-a ≠ 0 ∧
    ∃ H : aeval ![mixedX a b u v t, mixedY a b u v t] (equation false) = 0,
      ∃ p : FinitePoint K, fieldChart (chartEval false _ _ H) = fieldPoint (some p) ∧
        p.val.1 = ((v/u^2-b)/(1/u-a))^2 + 4-a-1/u ∧
        p.val.2 = ((v/u^2-b)/(1/u-a))*(a-p.val.1)-b := by
  obtain ⟨H, p, hp, ep⟩ := actualMixedField a b u v t ht h k
  refine ⟨(actualMixedSlope a b u v t hu ht).1, H, p, hp, ?_⟩
  rw [ep]
  exact actualMixedSecant a b u v t hu ht h k

end Q473.Legendre473.MixedOrigin
