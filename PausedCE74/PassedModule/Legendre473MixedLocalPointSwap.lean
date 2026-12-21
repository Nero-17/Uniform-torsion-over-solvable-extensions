import Legendre473MixedLocalPointAdd

noncomputable section
namespace Q473.Legendre473.MixedOrigin
open MvPolynomial Q473Plus.Lie
open scoped Classical
variable {K : Type} [Field K] [Algebra ℚ K] [CharZero K]

theorem mixedLocalPointSwap (f : Chart true →ₐ[ℚ] K) (p : FinitePoint K)
    (t : K) (ht : (1-f (x true)*p.val.1)*t = 1)
    (k : f (y true)^2 = f (x true)*(1-f (x true))*(1-3*f (x true))) :
    ∃ H : aeval ![mixedX p.val.1 p.val.2 (f (x true)) (f (y true)) t,
        mixedY p.val.1 p.val.2 (f (x true)) (f (y true)) t] (equation false) = 0,
      fieldChart (chartEval false _ _ H) =
        fieldPoint ((pointEquiv K).symm
          (pointEquiv K (infinityPoint (f (x true)) (f (y true)) k) +
            pointEquiv K (some p))) := by
  have ht' : (1-p.val.1*f (x true))*t = 1 := by
    rw [mul_comm p.val.1, ht]
  obtain ⟨H, he⟩ := mixedLocalPointAdd p f t ht'
  refine ⟨H, ?_⟩
  rw [add_comm (pointEquiv K (infinityPoint (f (x true)) (f (y true)) k))]
  exact he

end Q473.Legendre473.MixedOrigin