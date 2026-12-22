import Q473Plus.Effect.ProjectiveChangeCode
import Q473Plus.Effect.ProjectivePivots
namespace Q473Plus.Effect.Payload
open Atlas CategoryTheory AlgebraicGeometry
variable {K I J : Type} [Field K] {n : ℕ}

def pivotCode (j : J → Fin n) (i q : J) : FractionPair K n :=
  (.var (j i),.var (j q))

theorem pivotCode_correct {X : Scheme.{0}} [IsIntegral X] [Algebra K X.functionField]
    (g : X ⟶ projective I) (e : Fin n ≃ I) (base : live g) (idx : J → live g) (i q : J) :
    representsFraction (K := K) (fun r => genericRatios g base (e r))
      (pivotCode (fun k => e.symm (idx k).val) i q)
      ((pivots g (idx q) : X.functionField) / (pivots g (idx i) : X.functionField)) := by
  rw [← projective_ratios]
  exact projective_fraction g e base (idx q) (idx i).val

end Q473Plus.Effect.Payload
