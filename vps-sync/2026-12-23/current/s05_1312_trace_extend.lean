import Mathlib

namespace Q473.TraceExtend1312

theorem trace_extend {L : Type*} [AddCommGroup L] [Module ℤ L]
    [Module.Free ℤ L] [Module.Finite ℤ L] (f : L →ₗ[ℤ] L) :
    LinearMap.trace ℚ _ (f.baseChange ℚ) =
        algebraMap ℤ ℚ (LinearMap.trace ℤ L f) ∧
    LinearMap.trace ℝ _ (f.baseChange ℝ) =
        algebraMap ℤ ℝ (LinearMap.trace ℤ L f) ∧
    algebraMap ℚ ℝ (LinearMap.trace ℚ _ (f.baseChange ℚ)) =
        LinearMap.trace ℝ _ (f.baseChange ℝ) := by
  rw [LinearMap.trace_baseChange, LinearMap.trace_baseChange]
  simp

end Q473.TraceExtend1312
