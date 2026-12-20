import MetricTrace

namespace Q473Plus.Effect.RankTables
open Module

theorem rosati_integral_and_unit_of_lattice
    {E S T : Type} [Ring E] [StarRing E] [Norm E]
    [AddCommGroup S] [Module ℝ S] [FiniteDimensional ℝ S]
    [AddCommGroup T] {m : ℕ}
    (op : E →+* Module.End ℝ S) (r : E →+* Module.End ℤ T)
    (b : T ≃ₗ[ℤ] (Fin (2*m) → ℤ)) (w : Basis (Fin (2*m)) ℝ S)
    (inc : T →+ S) (matchBasis : ∀ i, inc (b.symm (Pi.single i 1)) = w i)
    (compat : ∀ y t, inc (r y t) = op y (inc t))
    (metric : ∀ x : E, ‖x‖ = Real.sqrt (LinearMap.trace ℝ S (op (star x * x)))) :
    ∃ etr : E →+ ℤ,
      (∀ x y : E, LinearMap.trace ℝ S (op (star x * y)) = (etr (star x * y) : ℝ)) ∧
      ‖(1 : E)‖ = Real.sqrt (2 * (m : ℝ)) := by
  obtain ⟨etr, h⟩ := geometric_integral_trace op r b w inc matchBasis compat
  refine ⟨etr, fun x y => h (star x * y), ?_⟩
  rw [metric, star_one, one_mul, map_one]
  change Real.sqrt (LinearMap.trace ℝ S (LinearMap.id : S →ₗ[ℝ] S)) = _
  rw [LinearMap.trace_id, finrank_eq_card_basis w]
  simp

end Q473Plus.Effect.RankTables
