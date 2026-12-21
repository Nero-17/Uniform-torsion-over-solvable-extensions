import Legendre473MixedLocalPointAdd
noncomputable section
namespace Q473.Legendre473.MixedOrigin
open MvPolynomial
open scoped Classical
variable {K : Type} [Field K] [Algebra ℚ K] [CharZero K]

theorem mixedLocalDecode (p : FinitePoint K) (f : Chart true →ₐ[ℚ] K)
    (t : K) (ht : (1-p.val.1*f (x true))*t = 1)
    (k : f (y true)^2 = f (x true)*(1-f (x true))*(1-3*f (x true))) :
    ∃ H : aeval ![mixedX p.val.1 p.val.2 (f (x true)) (f (y true)) t,
        mixedY p.val.1 p.val.2 (f (x true)) (f (y true)) t] (equation false) = 0,
      pointEquiv K ((fieldPointEquiv K).symm (fieldChart (chartEval false _ _ H))) =
        pointEquiv K (some p) +
          pointEquiv K (infinityPoint (f (x true)) (f (y true)) k) := by
  obtain ⟨H, he⟩ := mixedLocalPointAdd p f t ht
  refine ⟨H, ?_⟩
  rw [he]
  change pointEquiv K ((fieldPointEquiv K).symm ((fieldPointEquiv K)
    ((pointEquiv K).symm (pointEquiv K (some p) +
      pointEquiv K (infinityPoint (f (x true)) (f (y true)) k))))) = _
  rw [Equiv.symm_apply_apply, Equiv.apply_symm_apply]

end Q473.Legendre473.MixedOrigin
