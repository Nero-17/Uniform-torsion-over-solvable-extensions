import Q473Plus.Effect.OrthoBetti
namespace Q473Plus.Effect.RankTables
open Module

theorem riemann_adjoint {R U : Type} [Ring R] [StarRing R]
    [NormedAddCommGroup U] [InnerProductSpace ℝ U]
    (a : R →+* Module.End ℝ U) (J : Module.End ℝ U) (E : U →ₗ[ℝ] U →ₗ[ℝ] ℝ)
    (metric : ∀ v w, inner ℝ v w = E (J v) w)
    (hol : ∀ x v, J (a x v) = a x (J v))
    (adj : ∀ x v w, E (a x v) w = E v (a (star x) w)) :
    ∀ x v w, inner ℝ (a x v) w = inner ℝ v (a (star x) w) := by
  intro x v w
  rw [metric,metric,hol,adj]

end Q473Plus.Effect.RankTables
