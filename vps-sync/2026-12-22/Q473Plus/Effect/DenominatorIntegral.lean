import Q473Plus.Effect.MaxDenominator
import Mathlib.RingTheory.IntegralClosure.IsIntegral.AlmostIntegral
import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed

namespace Q473Plus.Effect.Degree

variable {K : Type} [Field K] (A : Subring K)

theorem denominator_escape [IsNoetherianRing A] [IsIntegrallyClosed A] [IsFractionRing A K]
    (y : K) (hy : y ∉ A) :
    ∃ z w : A, z ∈ denominatorIdeal A y ∧ w ∉ denominatorIdeal A y ∧ (w : K) = (z : K)*y := by
  by_contra bad
  obtain ⟨⟨a,d⟩,hd⟩ := IsLocalization.surj (nonZeroDivisors A) y
  have hd' : d.val ∈ denominatorIdeal A y := by
    change (d.val : K) * y ∈ A
    change y * (d.val : K) = (a : K) at hd
    rw [mul_comm,hd]
    exact a.property
  have powers (n : ℕ) : ∃ z : A, z ∈ denominatorIdeal A y ∧ (z : K) = (d.val : K) * y ^ n := by
    induction n with
    | zero => exact ⟨d.val,hd',by rw [pow_zero,mul_one]⟩
    | succ n ih =>
      obtain ⟨z,hz,he⟩ := ih
      let w : A := ⟨(z : K) * y,hz⟩
      refine ⟨w,Classical.byContradiction (fun hw => bad ⟨z,w,hz,hw,rfl⟩),?_⟩
      change (z : K) * y = _
      rw [he,pow_succ,mul_assoc]
  have almost : IsAlmostIntegral A y := by
    refine ⟨d.val,d.property,fun n => ?_⟩
    obtain ⟨z,_,he⟩ := powers n
    exact ⟨z,he⟩
  obtain ⟨b,hb⟩ := IsIntegrallyClosed.algebraMap_eq_of_integral
    (isAlmostIntegral_iff_isIntegral.mp almost)
  apply hy
  rw [← hb]
  exact b.property

end Q473Plus.Effect.Degree

