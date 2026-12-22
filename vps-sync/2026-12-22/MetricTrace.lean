import Q473Plus.Effect.LatticeBetti

namespace Q473Plus.Effect.RankTables
open Module

theorem geometric_integral_trace {E S T : Type} [Ring E]
    [AddCommGroup S] [Module ℝ S] [FiniteDimensional ℝ S] [AddCommGroup T] {n : ℕ}
    (op : E →+* Module.End ℝ S) (r : E →+* Module.End ℤ T)
    (b : T ≃ₗ[ℤ] (Fin n → ℤ)) (w : Basis (Fin n) ℝ S)
    (inc : T →+ S) (matchBasis : ∀ i, inc (b.symm (Pi.single i 1)) = w i)
    (compat : ∀ y t, inc (r y t) = op y (inc t)) :
    ∃ etr : E →+ ℤ, ∀ y, LinearMap.trace ℝ S (op y) = (etr y : ℝ) := by
  have hex (t : T) : inc t = ∑ i, (b t i : ℝ) • w i := by
    have h : b t = ∑ i, (b t i) • (Pi.single i 1 : Fin n → ℤ) := by
      ext j
      simp [Finset.sum_apply, Pi.single_apply]
    have ht := congrArg b.symm h
    rw [LinearEquiv.symm_apply_apply, map_sum] at ht
    have hi := congrArg inc ht
    simp only [map_sum, map_zsmul, matchBasis] at hi
    simpa only [Int.cast_smul_eq_zsmul] using hi
  let etr : E →+ ℤ :=
    { toFun := fun y => ∑ i : Fin n, b (r y (b.symm (Pi.single i 1))) i
      map_zero' := by simp
      map_add' := fun y z => by simp [Finset.sum_add_distrib] }
  refine ⟨etr, fun y => ?_⟩
  rw [LinearMap.trace_eq_matrix_trace ℝ w]
  change (∑ i : Fin n, LinearMap.toMatrix w w (op y) i i) =
    ((∑ i : Fin n, b (r y (b.symm (Pi.single i 1))) i : ℤ) : ℝ)
  rw [Int.cast_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hv := hex (r y (b.symm (Pi.single i 1)))
  rw [compat, matchBasis] at hv
  rw [LinearMap.toMatrix_apply, hv]
  simp [Finsupp.single_apply]

end Q473Plus.Effect.RankTables
