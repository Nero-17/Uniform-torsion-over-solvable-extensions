import Q473Plus.Effect.AmbientPull
import Q473Plus.Effect.ClosedSupport
import Q473Plus.Effect.ProjectiveProper
namespace Q473Plus.Effect.Payload
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Atlas
variable {K : Type} [Field K] {n : ℕ} (E : Fin n → List (Formula K (Fin n)))

theorem equationTarget_reduced : AlgebraicGeometry.IsReduced (equationTarget E) :=
  vanishingSubscheme_reduced _

theorem equationBase_proper : IsProper (equationBase E) := by
  have := target_closed E
  exact projective_proper (equationBase E) (equationCoordinates E)

theorem equationTarget_zero (i : Fin n) (p : Formula K (Fin n)) (hp : p ∈ E i) :
    letI := (baseRing (equationBase E) (equationCoordinates E ⁻¹ᵁ coordOpen i)).toAlgebra
    chartExpression (fun j => (equationCoordinates E).app _ (coordRatio j i)) p = 0 := by
  have := equationTarget_reduced E
  exact (ambientEquation_app i p (targetInclusion E)).symm.trans
    ((preimage_basicOpen_empty_iff _ _ _).mp (target_missing E i p hp))

theorem equationTarget_le (i : Fin n) :
    letI := (baseRing (equationBase E) (equationCoordinates E ⁻¹ᵁ coordOpen i)).toAlgebra
    equationIdeal (E i) ≤ RingHom.ker (MvPolynomial.aeval (R := K)
      (fun j => (equationCoordinates E).app _ (coordRatio j i))).toRingHom := by
  let _ := (baseRing (equationBase E) (equationCoordinates E ⁻¹ᵁ coordOpen i)).toAlgebra
  apply Ideal.span_le.mpr
  rintro _ ⟨p,hp,rfl⟩
  exact RingHom.mem_ker.mpr ((expression_aeval _ _).trans (equationTarget_zero E i p hp))
end Q473Plus.Effect.Payload
