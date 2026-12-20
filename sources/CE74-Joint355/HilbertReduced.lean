import Q473Plus.Effect.SmoothReduced
import Mathlib.AlgebraicGeometry.Morphisms.Etale

namespace Q473Plus.Effect.Payload
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

theorem hilbert_pullback_reduced {K : Type} [Field K] {A : Scheme.{0}}
    (m : A ⟶ A) [Etale m] (π : A ⟶ Spec (.of K)) [Smooth π] :
    AlgebraicGeometry.IsReduced (pullback m m) := by
  exact Q473Plus.Effect.RankTables.smoothReduced (pullback.fst m m ≫ π)

end Q473Plus.Effect.Payload
