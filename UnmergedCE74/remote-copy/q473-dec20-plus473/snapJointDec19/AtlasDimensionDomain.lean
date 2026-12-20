import CommonQuotient
import AtlasDimensionActual
namespace Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags
open AlgebraicGeometry CategoryTheory Atlas
set_option maxHeartbeats 2400000
set_option backward.isDefEq.respectTransparency false

theorem markedPair_domain {L : Type} [Field L] {X : Scheme.{0}} [IsIntegral X] {b : ℕ}
    (π : X ⟶ Spec (CommRingCat.of L)) (g : X ⟶ projective (Fin b))
    (j : live g) (E : List (Formula L (Fin b)))
    (rel : letI := (baseRing π (projectiveOpen g j)).toAlgebra
           relations (fun l => allRatio g l j) E) :
    IsDomain (affineEquations E) := by
  let U := projectiveOpen g j
  haveI : Nonempty U := j.property
  letI := (baseRing π U).toAlgebra
  let f := (MvPolynomial.aeval (R := L) (fun l => allRatio g l j)).toRingHom
  have hk : (PrimeSpectrum.comap f ⊥).asIdeal = equationIdeal E := rel
  haveI : (equationIdeal E).IsPrime := by
    rw [← hk]
    exact (PrimeSpectrum.comap f ⊥).isPrime
  unfold affineEquations
  infer_instance

#print axioms markedPair_domain
end Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags
