import Q473Plus.Effect.RealBettiCoordinates

namespace Q473Plus.Effect.RankTables
open Module

theorem fixed_integral_injective {R S T U : Type} [Ring R]
    [Ring S] [AddCommGroup T] [NormedAddCommGroup U] [InnerProductSpace ℝ U]
    {n : ℕ} {L : Subring R}
    (e : S ≃+* L) (r : S →+* Module.End ℤ T) (b : T ≃ₗ[ℤ] (Fin n → ℤ))
    (u : Basis (Fin n) ℝ U) (a : R →+* Module.End ℝ U)
    (faithful : Function.Injective a)
    (inc : T →+ U) (matchBasis : ∀ i, inc (b.symm (Pi.single i 1)) = u i)
    (compat : ∀ s t, inc (r s t) = a (e s).val (inc t)) :
    Function.Injective r := by
  intro x y h
  apply e.injective
  apply Subtype.ext
  apply faithful
  apply u.ext
  intro i
  rw [← matchBasis i, ← compat, ← compat, h]

end Q473Plus.Effect.RankTables
