import Q473Plus.Effect.ProjectiveChangeCode
import Q473Plus.Effect.FractionSubstitution
namespace Q473Plus.Effect.Payload
open Atlas AlgebraicGeometry CategoryTheory
variable {K I J : Type} [Field K] {n : ℕ}

def transitionRatioCode (test : Formula K (Fin n) → Bool) (j : J → Fin n)
    (p : J → J → FractionPair K n) (i q : J) : FractionPair K n :=
  FractionPair.transport test (fun k => (.var k,.var (j i))) (p i q)

variable {X : Scheme.{0}} [IsIntegral X] (g : X ⟶ projective I) [Algebra K X.functionField]
    (e : Fin n ≃ I) (idx : J → live g) (base : live g)
    (test : Formula K (Fin n) → Bool)
    (hz : ∀ u, test u = true ↔ chartExpression (fun k => genericRatios g base (e k)) u = 0)
    (p : J → J → FractionPair K n)

include hz in
theorem transitionRatioCode_rep (i q : J) {z : X.functionField}
    (hp : representsFraction (fun k => genericRatios g (idx i) (e k)) (p i q) z) :
    representsFraction (fun k => genericRatios g base (e k))
      (transitionRatioCode test (fun j => e.symm (idx j).val) p i q) z := by
  refine FractionPair.transport_rep hz ?_ hp
  intro k
  simpa only [Equiv.symm_apply_apply] using
    projective_fraction (K := K) g e base (idx i) (e k)

include hz in
theorem transitionRatioCode_correct (t : J → X.functionFieldˣ)
    (hp : ∀ i q, representsFraction (fun k => genericRatios g (idx i) (e k)) (p i q)
      ((t i : X.functionField) / (t q : X.functionField))) (i q : J) :
    representsFraction (fun k => genericRatios g base (e k))
      (transitionRatioCode test (fun j => e.symm (idx j).val) p i q)
      ((t i : X.functionField) / (t q : X.functionField)) :=
  transitionRatioCode_rep g e idx base test hz p i q (hp i q)
end Q473Plus.Effect.Payload

