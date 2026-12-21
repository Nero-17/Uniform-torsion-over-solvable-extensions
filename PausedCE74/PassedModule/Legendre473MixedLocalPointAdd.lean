import Legendre473MixedNonzeroEval
import Legendre473AddPoints

noncomputable section
namespace Q473.Legendre473.MixedOrigin
open MvPolynomial Q473Plus.Lie
open scoped Classical
variable {K : Type} [Field K] [Algebra ℚ K] [CharZero K]

private theorem localInfinityRelation (f : Chart true →ₐ[ℚ] K) :
    f (y true)^2 = f (x true)*(1-f (x true))*(1-3*f (x true)) := by
  have he := congrArg f (chart_equation true)
  unfold x y
  simp [equation] at he
  have hthree : f (chartQuot true 3) = (3 : K) := by
    rw [map_ofNat, map_ofNat]
  rw [hthree] at he
  exact sub_eq_zero.mp he

theorem mixedLocalPointAdd (p : FinitePoint K) (f : Chart true →ₐ[ℚ] K)
    (t : K) (ht : (1-p.val.1*f (x true))*t = 1) :
    ∃ H : aeval ![mixedX p.val.1 p.val.2 (f (x true)) (f (y true)) t,
        mixedY p.val.1 p.val.2 (f (x true)) (f (y true)) t] (equation false) = 0,
      fieldChart (chartEval false _ _ H) =
        fieldPoint ((pointEquiv K).symm
          (pointEquiv K (some p) + pointEquiv K
            (infinityPoint (f (x true)) (f (y true)) (localInfinityRelation f)))) := by
  by_cases hu : f (x true) = 0
  · obtain ⟨H, e⟩ := actualMixedOrigin p f hu t ht
    refine ⟨H, e.trans ?_⟩
    rw [infinityPoint, dif_pos hu]
    have hz : pointEquiv K none = 0 := rfl
    rw [hz, add_zero, Equiv.symm_apply_apply]
  · have hp : p.val.2^2 = p.val.1*(p.val.1-1)*(p.val.1-3) := by
      rw [p.property]
      ring
    obtain ⟨hd, H, q, e, hx, hy⟩ := mixedNonzeroEval p.val.1 p.val.2
      (f (x true)) (f (y true)) t hu ht hp (localInfinityRelation f)
    refine ⟨H, e.trans ?_⟩
    apply congrArg (fieldPoint (K := K))
    apply (pointEquiv K).injective
    rw [Equiv.apply_symm_apply, infinityPoint, dif_neg hu]
    have hne := (sub_ne_zero.mp hd).symm
    have hs : (f (y true) / f (x true)^2 - p.val.2) / (1 / f (x true) - p.val.1) =
        (p.val.2 - f (y true) / f (x true)^2) / (p.val.1 - 1 / f (x true)) := by
      rw [← neg_sub p.val.2, ← neg_sub p.val.1, neg_div_neg_eq]
    have hr := legendre473_chart_backward
      (f (x true)) (f (y true)) hu (localInfinityRelation f)
    obtain ⟨_, he⟩ := secant_add_some
      ((finitePoint_iff _ _).mpr p.property)
      ((finitePoint_iff _ _).mpr hr) hne hs hx hy
    exact he.symm

end Q473.Legendre473.MixedOrigin

