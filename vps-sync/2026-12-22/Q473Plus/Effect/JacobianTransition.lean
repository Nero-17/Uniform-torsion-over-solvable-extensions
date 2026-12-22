import Q473Plus.Effect.ProjectiveChangeCode
import Q473Plus.Effect.EquationCrossChart
import Q473Plus.Effect.DomainTest
import Q473Plus.Effect.JacobianCode
namespace Q473Plus.Effect.Payload
open Atlas Module KaehlerDifferential LineProjector AlgebraicGeometry CategoryTheory
variable {K R I : Type} [Field K] [CommRing R] [IsDomain R] [Algebra K R]
    [Encodable K] [DecidableEq K] [DecidableEq R] [Algebra.Smooth K R] {n m : ℕ}
    (x : Fin n → R) (full : Algebra.adjoin K (Set.range x) = ⊤)
    (E : List (Formula K (Fin n))) (rel : relations x E)

def jacobianTransition (σ τ : Fin m → Fin n) (j : Fin n) : FractionPair K n :=
  let test := domainTest x E rel
  projectiveChangeCode (jacobianCode x full E rel test.val test.property).val σ τ j

variable {X : Scheme.{0}} [IsIntegral X] (g : X ⟶ projective I)
  [Algebra K X.functionField] [Algebra R X.functionField]
  [IsScalarTower K R X.functionField] [IsFractionRing R X.functionField]
  [FiniteDimensional X.functionField (KaehlerDifferential K X.functionField)]

set_option maxHeartbeats 800000 in
theorem jacobianTransition_correct
    (dim : finrank X.functionField (KaehlerDifferential K X.functionField) = m)
    (u : surviving (minorProjector (jacobianSearch x full E rel).val (subsetRows n m)))
    (B : CrossChart K X.functionField m) (e : Fin n ≃ I) (d : Fin B.n ≃ I)
    (i j : live g) (ha : algebraMap R X.functionField ∘ x = fun r => genericRatios g i (e r))
    (hb : B.x = fun r => genericRatios g j (d r)) :
    let A := equationCrossChart X.functionField m x full E rel u
    representsFraction A.x (jacobianTransition x full E rel (subsetRows n m u)
      (fun k => e.symm (d (B.σ k))) (e.symm j.val))
      ((A.basis dim).det (B.basis dim)) := by
  let A := equationCrossChart X.functionField m x full E rel u
  let test := domainTest x E rel
  let P := jacobianCode x full E rel test.val test.property
  refine projectiveChangeCode_correct g dim A B e d i j ha hb P.val ?_
  intro r s
  have h : chartExpression x (P.val r s) = (jacobianSearch x full E rel).val r s :=
    congrArg (fun M => M r s) P.property
  exact (expression_map (IsScalarTower.toAlgHom K R X.functionField) x (P.val r s)).symm.trans
    (congrArg (algebraMap R X.functionField) h)

end Q473Plus.Effect.Payload
