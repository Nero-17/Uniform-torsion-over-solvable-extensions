import Legendre473TranslatedCubicOrigin
import Legendre473CubicFieldOutput

namespace Q473.Legendre473
open SumOverlap Q473Plus.Lie
open scoped Classical
local instance : terminal19Curve.IsElliptic := ⟨terminal19_curve_smooth⟩
variable {K : Type} [Field K] [Algebra ℚ K] [CharZero K]

theorem translatedCubicFieldUnits (p q : FinitePoint K)
    (h : IsUnit (translatedCubicPrincipal p q)) :
    cubicDifference p.val.1 q.val.1 ≠ 0 ∧
    1 + (4 - p.val.1 - q.val.1) * ((p.val.2 + q.val.2) *
      (cubicDifference p.val.1 q.val.1)⁻¹)^2 ≠ 0 := by
  let c := cubicDifference p.val.1 q.val.1
  have e : translatedCubicPrincipal p q = c * (c^2 +
      (4 - p.val.1 - q.val.1) * (p.val.2 + q.val.2)^2) := by
    unfold translatedCubicPrincipal c cubicDifference
    ring
  rw [e, isUnit_iff_ne_zero, mul_ne_zero_iff] at h
  refine ⟨h.1, ?_⟩
  have hi : c * c⁻¹ = 1 := mul_inv_cancel₀ h.1
  change 1 + (4 - p.val.1 - q.val.1) * ((p.val.2 + q.val.2) * c⁻¹)^2 ≠ 0
  have eq : 1 + (4 - p.val.1 - q.val.1) * ((p.val.2 + q.val.2) * c⁻¹)^2 =
      (c^2 + (4 - p.val.1 - q.val.1) * (p.val.2 + q.val.2)^2) * (c⁻¹)^2 := by
    calc
      _ = (c * c⁻¹)^2 + (4 - p.val.1 - q.val.1) * ((p.val.2 + q.val.2) * c⁻¹)^2 := by rw [hi, one_pow]
      _ = _ := by ring
  rw [eq]
  exact mul_ne_zero h.2 (pow_ne_zero _ (inv_ne_zero h.1))

theorem translatedCubicField (u v w z : K)
    (h : v^2 = u*(1-u)*(1-3*u)) (k : z^2 = w*(1-w)*(1-3*w))
    (ho : IsUnit (translatedCubicPrincipal (translatedInfinityFinite u v h)
      (translatedInfinityFinite w z k))) :
    ∃ r : Chart true →ₐ[ℚ] K,
      pointEquiv K ((fieldPointEquiv K).symm (fieldChart r)) =
        pointEquiv K (reciprocalInfinityInput u v h) +
        pointEquiv K (reciprocalInfinityInput w z k) := by
  obtain ⟨hd, hn⟩ := translatedCubicFieldUnits _ _ ho
  obtain ⟨r, hr⟩ := cubic_field_output (translatedInfinityFinite u v h)
    (translatedInfinityFinite w z k) hd hn
  exact ⟨r, hr.trans (translatedCubicSumRestore u v w z h k)⟩
end Q473.Legendre473
