import Mathlib.RingTheory.Nullstellensatz
namespace Q473Plus.Effect.Atlas
open MvPolynomial
variable {k Ω σ : Type*} [Field k] [Field Ω] [Algebra k Ω] [IsAlgClosed Ω] [Finite σ]
    {I J : Ideal (MvPolynomial σ k)}

theorem radical_eq_of_points (h : zeroLocus Ω I = zeroLocus Ω J) :
    I.radical = J.radical := by
  simpa only [vanishingIdeal_zeroLocus_eq_radical] using congrArg (vanishingIdeal k) h

theorem ideal_eq_of_points (hi : I.IsRadical) (hj : J.IsRadical)
    (h : zeroLocus Ω I = zeroLocus Ω J) : I = J :=
  hi.radical.symm.trans ((radical_eq_of_points h).trans hj.radical)

/-- For cones containing their vertices, only the nonzero representatives need comparison. -/
theorem cone_eq_of_points (hi : I.IsRadical) (hj : J.IsRadical)
    (oi : (0 : σ → Ω) ∈ zeroLocus Ω I) (oj : (0 : σ → Ω) ∈ zeroLocus Ω J)
    (h : ∀ x : σ → Ω, x ≠ 0 → (x ∈ zeroLocus Ω I ↔ x ∈ zeroLocus Ω J)) :
    I = J := by
  apply ideal_eq_of_points (Ω := Ω) hi hj
  ext x
  by_cases hx : x = 0
  · subst x
    exact iff_of_true oi oj
  exact h x hx

end Q473Plus.Effect.Atlas
