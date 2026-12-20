import Q473Plus.Effect.PrimitiveGeometry
import Mathlib.RingTheory.Localization.Integral

namespace Q473Plus.Effect.FiniteProof.Lift19
open scoped nonZeroDivisors

theorem integralMultiple21 {R K L : Type} [CommRing R] [IsDomain R] [Field K] [Field L]
    [Algebra R K] [IsFractionRing R K] [Algebra K L] [Algebra R L] [IsScalarTower R K L]
    (z : L) (hz : IsIntegral K z) :
    ∃ a : R, a ≠ 0 ∧ IsIntegral R (algebraMap R L a * z) := by
  obtain ⟨a, ha⟩ := IsIntegral.exists_multiple_integral_of_isLocalization R⁰ z hz
  refine ⟨a, mem_nonZeroDivisors_iff_ne_zero.mp a.property, ?_⟩
  rw [Submonoid.smul_def, Algebra.smul_def] at ha
  exact ha

#print axioms integralMultiple21
end Q473Plus.Effect.FiniteProof.Lift19
