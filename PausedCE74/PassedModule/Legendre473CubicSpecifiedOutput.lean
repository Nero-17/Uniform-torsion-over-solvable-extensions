import Legendre473CubicOutputSpec
import Legendre473TranslatedCubicField
import Legendre473InversePairField

namespace Q473.Legendre473
open SumOverlap CategoryTheory AlgebraicGeometry Q473Plus.Lie
open scoped Classical
set_option backward.isDefEq.respectTransparency false
variable {K : Type} [Field K] [Algebra ℚ K] [CharZero K]

theorem cubicSpecifiedOutput (p q : FinitePoint K) (k e : K)
    (hk : cubicDifference p.val.1 q.val.1*k = 1)
    (he : inversePairA p.val.1 q.val.1 ((p.val.2+q.val.2)*k)*e = 1)
    (r : Chart true →ₐ[ℚ] K)
    (hx : r (x true) = ((p.val.2+q.val.2)*k)^2*e)
    (hy : r (y true) = inversePairC p.val.1 q.val.1 p.val.2
      ((p.val.2+q.val.2)*k)*e^2) :
    pointEquiv K ((fieldPointEquiv K).symm (fieldChart r)) =
      pointEquiv K (some p) + pointEquiv K (some q) := by
  by_cases hs : p.val.2+q.val.2 = 0
  · have hpq := cubic_sum_zero_same_x p.val.1 q.val.1 p.val.2 q.val.2 k
      (by rw [p.property]; ring)
      (by rw [q.property]; ring) hk hs
    have hq : q = FinitePoint.flip p := by
      apply Subtype.ext
      exact Prod.ext hpq.symm (by change q.val.2 = -p.val.2; linear_combination hs)
    have hz : r (x true) = 0 := by simp [hx,hs]
    rw [infinityEval_unique r hz,hq,actual_point_flip,add_neg_cancel]
    change pointEquiv K ((fieldPointEquiv K).symm (fieldPointEquiv K none)) = 0
    rw [Equiv.symm_apply_apply] <;> rfl
  have hd := left_ne_zero_of_mul_eq_one hk
  have hki : k = (cubicDifference p.val.1 q.val.1)⁻¹ := by
    apply mul_left_cancel₀ hd
    rw [hk,mul_inv_cancel₀ hd]
  have hn := left_ne_zero_of_mul_eq_one he
  rw [hki] at hn
  obtain ⟨f,l,v,hl,hv,hlft,hrgt,hout⟩ :=
    actual_sum_reciprocal_local_input p q hs hd hn
  have ha : a f = p.val.1 := by
    change (f.comp left) (x false) = _
    rw [hlft]
    exact chartEval_x false _ _ (finitePoint_relation p)
  have hb : b f = q.val.1 := by
    change (f.comp right) (x false) = _
    rw [hrgt]
    exact chartEval_x false _ _ (finitePoint_relation q)
  have hc : c f = p.val.2 := by
    change (f.comp left) (y false) = _
    rw [hlft]
    exact chartEval_y false _ _ (finitePoint_relation p)
  have hd' : d f = q.val.2 := by
    change (f.comp right) (y false) = _
    rw [hrgt]
    exact chartEval_y false _ _ (finitePoint_relation q)
  have hkl : l = k := by
    apply mul_left_cancel₀ hd
    rw [hk]
    simpa only [ha,hb] using hl
  have ht : t f l = (p.val.2+q.val.2)*k := by rw [t,hc,hd',hkl]
  have hve : v = e := by
    apply mul_left_cancel₀ (left_ne_zero_of_mul_eq_one he)
    rw [he]
    simpa only [ha,hb,ht,inversePairA] using hv
  have hr : r = reciprocal f l v hl hv := by
    unfold reciprocal
    apply chartEval_unique
    · rw [hx,ht,hve]
    · rw [hy,ht,hve,ha,hb,hc]
      unfold inversePairC inversePairA
      ring
  rw [hr]
  exact hout

theorem translatedCubicSpecifiedRestore (u v w z : K)
    (h : v^2 = u*(1-u)*(1-3*u)) (b : z^2 = w*(1-w)*(1-3*w))
    (k e : K) (hk : cubicDifference (3*u) (3*w)*k = 1)
    (he : inversePairA (3*u) (3*w) ((-3*v + -3*z)*k)*e = 1)
    (r : Chart true →ₐ[ℚ] K)
    (hx : r (x true) = ((-3*v + -3*z)*k)^2*e)
    (hy : r (y true) = inversePairC (3*u) (3*w) (-3*v) ((-3*v + -3*z)*k)*e^2) :
    Spec.map (CommRingCat.ofHom r.toRingHom) ≫ legendreInr =
      (fieldPoint ((pointEquiv K).symm
        (pointEquiv K (reciprocalInfinityInput u v h) +
         pointEquiv K (reciprocalInfinityInput w z b)))).left := by
  have hr := cubicSpecifiedOutput (translatedInfinityFinite u v h)
    (translatedInfinityFinite w z b) k e hk he r hx hy
  have ht := hr.trans (translatedCubicSumRestore u v w z h b)
  have heq := congrArg (pointEquiv K).symm ht
  rw [Equiv.symm_apply_apply] at heq
  have hv := congrArg (fieldPointEquiv K) heq
  rw [Equiv.apply_symm_apply] at hv
  exact congrArg (fun a : fieldSource K ⟶ fieldTarget => a.left) hv
end Q473.Legendre473