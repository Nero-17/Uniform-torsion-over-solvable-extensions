import Legendre473BaseTerminal
import Legendre473EndLower

namespace Q473.Legendre473
open CategoryTheory Q473.Main Q473.ModelBridge Q473.Variety Q473Plus.Lie

theorem pointIdentification_galois (A : AbelianVariety ℚ) (i : fieldTarget ≅ A.obj)
    (σ : Gal ℚ) (p : FinitePoint (AlgebraicClosure ℚ)) :
    let τ : AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ := σ
    σ • pointIdentification A i (some p) =
      pointIdentification A i (some (FinitePoint.map τ.toRingEquiv.toRingHom p)) := by
  let τ : AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ := σ
  have ht : τ.toAlgHom.comp ((finiteEquiv (AlgebraicClosure ℚ)).symm p) =
      (finiteEquiv (AlgebraicClosure ℚ)).symm
        (FinitePoint.map τ.toRingEquiv.toRingHom p) := by
    apply (finiteEquiv (AlgebraicClosure ℚ)).injective
    rw [finiteEquiv_natural, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
    rfl
  change σ • pointIdentification A i (some p) =
    pointIdentification A i (some (FinitePoint.map τ.toRingEquiv.toRingHom p))
  rw [pointIdentification_some, pointIdentification_some, ← ht]
  exact geometricChartSection_gal A (chartInclusion false ≫ i.hom) _ σ

end Q473.Legendre473

namespace Q473Plus.Effect.RankTables
open Q473.Main Q473.ModelBridge Q473.DepthBridge Q473.Variety Q473.PrimeBridge
open Q473.Fields Q473Plus.Lie Q473.Division Q473.GroupTheory Q473.Rank
open Q473.Polar Coleman Matrix Q473.Legendre473 CategoryTheory
local instance : terminal19Curve.IsElliptic := ⟨terminal19_curve_smooth⟩

theorem legendre473_lower_actual_points {g d : ℕ} (hg : 0 < g) (hd : 0 < d)
    (analytic : GeometricUniformisation) (A : AbelianVariety ℚ)
    (i : fieldTarget ≅ A.obj)
    (hzero : pointIdentification A i none = 0)
    (hneg : ∀ p, pointIdentification A i (some (FinitePoint.flip p)) =
      -pointIdentification A i (some p))
    (ι : AlgebraicClosure ℚ →+* ℂ)
    (singularModulus : legendre473_complexEnd A ι →
      IsIntegral ℤ (algebraMap ℚ ℂ terminal19Curve.j)) :
    ∃ m : Member g d, ∀ h : ℕ,
      Nonempty ((Fin g → Fin 2 → ZMod (2 ^ (2 ^ h))) ↪
        ↥(m.variety.fieldTorsion (solvableLayer m.K h))) :=
  legendre473_lower_of_complex_end hg hd analytic A
    (ofFinitePointEquiv (pointIdentification A i) hzero hneg
      (pointIdentification_galois A i)) ι singularModulus

end Q473Plus.Effect.RankTables
