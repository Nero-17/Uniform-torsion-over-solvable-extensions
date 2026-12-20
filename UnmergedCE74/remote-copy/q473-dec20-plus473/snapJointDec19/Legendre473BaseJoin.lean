import Legendre473BaseCoordinates
import Legendre473BaseAffine
import Legendre473BaseSpec

noncomputable section
namespace Q473.Legendre473
open CategoryTheory Q473.Variety Q473Plus.Lie

def chartCoordinates {A : AbelianVariety ℚ}
    (j : chartOver false ⟶ A.obj)
    (e : Option (FinitePoint (AlgebraicClosure ℚ)) ≃ A.Points)
    (he : ∀ p, e (some p) = (show A.Points from
      geometricChartPoint ((finiteEquiv (AlgebraicClosure ℚ)).symm p) ≫ j))
    (hzero : e none = 0)
    (hneg : ∀ p, e (some (FinitePoint.flip p)) = -e (some p)) :
    Terminal21Coordinates A := by
  refine ofFinitePointEquiv e hzero hneg ?_
  intro σ p
  let τ : AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ := σ
  have ht : τ.toAlgHom.comp ((finiteEquiv (AlgebraicClosure ℚ)).symm p) =
      (finiteEquiv (AlgebraicClosure ℚ)).symm
        (FinitePoint.map τ.toRingEquiv.toRingHom p) := by
    apply (finiteEquiv (AlgebraicClosure ℚ)).injective
    rw [finiteEquiv_natural, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
    rfl
  change σ • e (some p) = e (some (FinitePoint.map τ.toRingEquiv.toRingHom p))
  rw [he, he, ← ht]
  exact geometricChartSection_gal A j _ σ

end Q473.Legendre473
