import Mathlib

namespace Q473.CE74.SolvQuot
open LieAlgebra

variable (K L : Type*) [Field K] [LieRing L] [LieAlgebra K L]

theorem quotient_derived_zero (N : ℕ) :
    derivedSeries K (L ⧸ derivedSeries K L N) N = ⊥ := by
  let I := derivedSeries K L N
  change derivedSeries K (L ⧸ I) N = ⊥
  rw [← LieIdeal.derivedSeries_map_eq N I.surjective_mkQ,
      LieIdeal.map_eq_bot_iff, I.mkQ_ker]

instance quotient_solvable (N : ℕ) :
    LieAlgebra.IsSolvable (L ⧸ derivedSeries K L N) :=
  (LieAlgebra.isSolvable_iff K _).mpr ⟨N, quotient_derived_zero K L N⟩

end Q473.CE74.SolvQuot

#print axioms Q473.CE74.SolvQuot.quotient_derived_zero
#print axioms Q473.CE74.SolvQuot.quotient_solvable
