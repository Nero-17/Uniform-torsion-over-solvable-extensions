import MetricRankLocal

namespace Q473Plus.Effect.RankTables

theorem metric_end_basis {E : Type} [Ring E]
    {S : Type} [NormedAddCommGroup S] [InnerProductSpace ℝ S]
    (op : E →+* Module.End ℝ S) (opInj : Function.Injective op)
    {T : Type} [AddCommGroup T] {n : ℕ} (r : E →+* Module.End ℤ T)
    (bInt : T ≃ₗ[ℤ] (Fin n → ℤ)) (wReal : Module.Basis (Fin n) ℝ S)
    (inc : T →+ S) (matchInt : ∀ j, inc (bInt.symm (Pi.single j 1)) = wReal j)
    (compatible : ∀ y t, inc (r y t) = op y (inc t)) :
    ∃ rankE : ℕ, Nonempty (Module.Basis (Fin rankE) ℤ E) := by
  have inj : Function.Injective r := by
    intro x y h
    apply opInj
    apply wReal.ext
    intro j
    rw [← matchInt j, ← compatible, ← compatible, h]
  letI : Module.Free ℤ T := Module.Free.of_equiv bInt.symm
  letI : Module.Finite ℤ T := Module.Finite.of_injective bInt.toLinearMap bInt.injective
  let L : E →ₗ[ℤ] (T →ₗ[ℤ] T) := r.toAddMonoidHom.toIntLinearMap
  have hinj : Function.Injective L := inj
  letI : Module.Finite ℤ E := Module.Finite.of_injective L hinj
  letI : Module.Free ℤ E := Module.Free.of_equiv (LinearEquiv.ofInjective L hinj).symm
  exact ⟨Module.finrank ℤ E, ⟨Module.finBasis ℤ E⟩⟩

#print axioms metric_end_basis
end Q473Plus.Effect.RankTables
