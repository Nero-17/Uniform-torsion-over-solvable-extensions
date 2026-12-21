import Legendre473MixedGlobalCases
import Legendre473AddPoints

noncomputable section
namespace Q473.Legendre473.MixedOrigin
open MvPolynomial
open scoped Classical
variable {K : Type} [Field K] [Algebra ℚ K] [CharZero K]

theorem mixedLocalPointAdd (p : FinitePoint K) (f : Chart true →ₐ[ℚ] K)
    (t : K) (ht : (1-p.val.1*f (x true))*t = 1) :
    ∃ H : aeval ![mixedX p.val.1 p.val.2 (f (x true)) (f (y true)) t,
        mixedY p.val.1 p.val.2 (f (x true)) (f (y true)) t] (equation false) = 0,
      fieldChart (chartEval false _ _ H) =
        fieldPoint ((pointEquiv K).symm
          (pointEquiv K (some p) + pointEquiv K
            (infinityPoint (f (x true)) (f (y true)) (mixedInfinityRelation f)))) := by
  obtain ⟨H, q, e, hc⟩ := mixedFieldCases p f t ht (mixedInfinityRelation f)
  refine ⟨H, e.trans ?_⟩
  apply congrArg (fieldPoint (K := K))
  apply (pointEquiv K).injective
  rw [Equiv.apply_symm_apply]
  rcases hc with ⟨hu, rfl⟩ | ⟨hu, hd, hx, hy⟩
  · rw [infinityPoint, dif_pos hu]
    change pointEquiv K (some p) = pointEquiv K (some p) + 0
    exact (add_zero _).symm
  · rw [infinityPoint, dif_neg hu]
    have hne := (sub_ne_zero.mp hd).symm
    have hs : (f (y true) / f (x true)^2 - p.val.2) / (1 / f (x true) - p.val.1) =
        (p.val.2 - f (y true) / f (x true)^2) / (p.val.1 - 1 / f (x true)) := by
      rw [← neg_sub p.val.2, ← neg_sub p.val.1, neg_div_neg_eq]
    have hr := Q473Plus.Lie.legendre473_chart_backward
      (f (x true)) (f (y true)) hu (mixedInfinityRelation f)
    obtain ⟨_, he⟩ := secant_add_some
      ((finitePoint_iff _ _).mpr p.property)
      ((finitePoint_iff _ _).mpr hr) hne hs hx hy
    exact he.symm

end Q473.Legendre473.MixedOrigin
