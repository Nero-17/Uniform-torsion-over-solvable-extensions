import Legendre473MixedSpec
import Legendre473MixedEquation

noncomputable section
namespace Q473.Legendre473.MixedOrigin
open MvPolynomial
variable {K : Type} [Field K] [Algebra ℚ K]

theorem actualMixedOrigin (p : FinitePoint K) (f : Chart true →ₐ[ℚ] K)
    (hu : f (x true) = 0) (t : K) (ht : (1-p.val.1*f (x true))*t = 1) :
    ∃ h : aeval ![mixedX p.val.1 p.val.2 (f (x true)) (f (y true)) t,
        mixedY p.val.1 p.val.2 (f (x true)) (f (y true)) t] (equation false) = 0,
      fieldChart (chartEval false _ _ h) = fieldPoint (some p) := by
  have ht' : t = 1 := by simpa [hu] using ht
  subst t
  exact mixedField_origin p f hu

theorem actualMixedSlope (a b u v t : K) (hu : u ≠ 0) (ht : (1-a*u)*t = 1) :
    1/u-a ≠ 0 ∧ (v/u^2-b)/(1/u-a) = (v-b*u^2)*t/u := by
  have hx : 1/u-a ≠ 0 := by
    intro h
    have hz : 1-a*u = 0 := by
      rw [← sub_eq_zero.mp h, div_mul_cancel₀ _ hu, sub_self]
    rw [hz, zero_mul] at ht
    exact zero_ne_one ht
  refine ⟨hx, (div_eq_iff hx).2 ?_⟩
  calc
    _ = (v-b*u^2)/u^2 := by field_simp <;> ring
    _ = (v-b*u^2)*((1-a*u)*t)/u^2 := by rw [ht, mul_one]
    _ = _ := by field_simp <;> ring

theorem actualMixedSecant (a b u v t : K) (hu : u ≠ 0)
    (ht : (1-a*u)*t = 1) (h : b^2 = a*(a-1)*(a-3))
    (k : v^2 = u*(1-u)*(1-3*u)) :
    mixedX a b u v t = ((v/u^2-b)/(1/u-a))^2 + 4-a-1/u ∧
    mixedY a b u v t = ((v/u^2-b)/(1/u-a))*(a-mixedX a b u v t)-b := by
  rw [(actualMixedSlope a b u v t hu ht).2]
  unfold mixedX mixedY
  constructor
  · apply mul_left_cancel₀ (pow_ne_zero 2 hu)
    calc
      _ = ((v-b*u^2)^2-(u^2*(a-4)+u)*(1-a*u)^2)*t^2 := by
        rw [← mul_assoc, secant_horizontal a b u v h k]
      _ = (v-b*u^2)^2*t^2-(u^2*(a-4)+u)*((1-a*u)*t)^2 := by ring
      _ = _ := by rw [ht]; field_simp <;> ring
  · apply congrArg (fun z : K => z-b)
    apply mul_left_cancel₀ hu
    calc
      _ = (v-b*u^2)*(a*(1-a*u)^2-numerator a b u v)*t^3 := by
        rw [← mul_assoc, secant_vertical a b u v k]
      _ = (v-b*u^2)*t*(a*((1-a*u)*t)^2-numerator a b u v*t^2) := by ring
      _ = _ := by rw [ht]; field_simp <;> ring

theorem actualMixedField (a b u v t : K) (ht : (1-a*u)*t = 1)
    (h : b^2 = a*(a-1)*(a-3)) (k : v^2 = u*(1-u)*(1-3*u)) :
    ∃ H : aeval ![mixedX a b u v t, mixedY a b u v t] (equation false) = 0,
      ∃ p : FinitePoint K, fieldChart (chartEval false _ _ H) = fieldPoint (some p) ∧
        p.val = (mixedX a b u v t, mixedY a b u v t) := by
  have hm := mixed_equation a b u v t h k ht
  have H : aeval ![mixedX a b u v t, mixedY a b u v t] (equation false) = 0 := by
    simp [equation] <;> first | exact hm | linear_combination hm | linear_combination -hm
  refine ⟨H, finiteEquiv K (chartEval false _ _ H), ?_, ?_⟩
  · change _ = fieldChart ((finiteEquiv K).symm (finiteEquiv K (chartEval false _ _ H)))
    rw [Equiv.symm_apply_apply]
  · change (chartEval false _ _ H (x false), chartEval false _ _ H (y false)) = _
    simp

end Q473.Legendre473.MixedOrigin
