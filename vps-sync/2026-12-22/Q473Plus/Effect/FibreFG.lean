import Mathlib.FieldTheory.IntermediateField.Adjoin.Algebra

namespace Q473Plus.Effect.Degree

theorem fibre_fg (k : Type) {K J : Type} [Field k] [Field K] [Algebra k K]
    [Finite J] {e : ℕ} (z : J × Fin e → K) :
    (⊤ : IntermediateField k (IntermediateField.adjoin k (Set.range z))).FG :=
  IntermediateField.fg_top_iff.mpr (IntermediateField.essFiniteType_iff.mpr
    (IntermediateField.fg_adjoin_of_finite (Set.finite_range z)))

end Q473Plus.Effect.Degree

