import Q473Plus.Effect.AffineDimension
import Q473Plus.Effect.DifferentialRank
namespace Q473Plus.Effect.Payload
open AlgebraicGeometry CategoryTheory
theorem rank_matches {K : Type} [Field K] [CharZero K] {X : Scheme.{0}}
    [IsIntegral X] (π : X ⟶ Spec (CommRingCat.of K)) [LocallyOfFiniteType π]
    (n : ℕ) (h : topologicalKrullDim X = n) :
    letI := baseField π
    n = Module.finrank X.functionField (KaehlerDifferential K X.functionField) := by
  let _ := baseField π
  obtain ⟨m, hm, t⟩ := function_field_dimension π
  have eq : m = n := by exact_mod_cast hm.symm.trans h
  subst m
  exact differential_rank_of_trdeg t
end Q473Plus.Effect.Payload
