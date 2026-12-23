import Mathlib

open MeasureTheory Filter Topology

namespace Q473Plus

theorem s10_2407_apply_conditional {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (E : ℕ → Set Ω)
    (meas : ∀ n, MeasurableSet (E n)) (dec : Antitone E)
    (zero : μ (⋂ n, E n) = 0)
    (a b : ℕ → ℕ)
    (ratio : ∀ n, (μ (E n)).toReal = (a n : ℝ) / (b n : ℝ)) :
    Tendsto (fun n => (a n : ℝ) / (b n : ℝ)) atTop (𝓝 0) := by
  have h := tendsto_measure_iInter_atTop (μ := μ)
    (fun n => (meas n).nullMeasurableSet) dec ⟨0, measure_ne_top μ (E 0)⟩
  rw [zero] at h
  simpa only [Function.comp_def, ratio, ENNReal.toReal_zero] using
    (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp h

end Q473Plus
