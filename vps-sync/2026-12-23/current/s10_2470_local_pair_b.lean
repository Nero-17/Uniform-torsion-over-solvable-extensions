import Mathlib

namespace Q473.CE74

-- Schmid (1973), p. 233, Theorem 4.12. Work in a chart at each stratum.
-- The orbit assertion is evaluated at one admissible imaginary parameter.
theorem s10_2470_local_pair_b {X F Q L I : Type*} [TopologicalSpace X]
    [TopologicalSpace Q] [T2Space Q] [Zero Q] [Zero L]
    (punctured : Set X) (dense : Dense punctured) (domain : Set F)
    (period extended : X → F) (holomorphic : (X → F) → Prop)
    (logs : I → L) (vanish : ∀ i, logs i = 0)
    (orbit : (I → L) → X → F → F) (atZero : ∀ x f, orbit 0 x f = f)
    (schmidHol : holomorphic extended)
    (untwisted : ∀ x ∈ punctured, extended x = orbit logs x (period x))
    (interior : ∀ x ∈ punctured, period x ∈ domain)
    (schmidOrbit : ∀ x ∉ punctured, orbit logs x (extended x) ∈ domain)
    (quotientDifferential : X → Q) (cont : Continuous quotientDifferential)
    (horizontal : ∀ x ∈ punctured, quotientDifferential x = 0) :
    holomorphic extended ∧ Set.EqOn extended period punctured ∧
      (∀ x, extended x ∈ domain) ∧ ∀ x, quotientDifferential x = 0 := by
  have hz : logs = 0 := funext vanish
  have same : Set.EqOn extended period punctured := by
    intro x hx
    rw [untwisted x hx, hz, atZero]
  refine ⟨schmidHol, same, ?_, ?_⟩
  · intro x
    by_cases hx : x ∈ punctured
    · rw [same hx]
      exact interior x hx
    · have h := schmidOrbit x hx
      rwa [hz, atZero] at h
  · have closed : IsClosed {x | quotientDifferential x = 0} :=
      isClosed_eq cont continuous_const
    have sub : punctured ⊆ {x | quotientDifferential x = 0} :=
      fun x hx => horizontal x hx
    exact fun x => closure_minimal sub closed (dense x)

end Q473.CE74
