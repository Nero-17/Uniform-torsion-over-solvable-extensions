import Legendre473ProperFinite
import Legendre473GlueMap

noncomputable section
namespace Q473.Legendre473
open AlgebraicGeometry CategoryTheory Polynomial

def chartProjection (b : Bool) :
    Spec (CommRingCat.of (Chart b)) ⟶ Spec (CommRingCat.of ℚ[X]) :=
  Spec.map (CommRingCat.ofHom (aeval (x b) : ℚ[X] →ₐ[ℚ] Chart b).toRingHom)

theorem chartProjection_finite (b : Bool) : IsFinite (chartProjection b) := by
  unfold chartProjection
  rw [IsFinite.SpecMap_iff]
  exact chart_finite b

theorem chartProjection_transition (b : Bool) :
    (overlapMap b).comp ((IsScalarTower.toAlgHom ℚ (Chart (!b)) (Overlap (!b))).comp
      (aeval (x (!b)) : ℚ[X] →ₐ[ℚ] Chart (!b))) =
      (aeval (invX b) : ℚ[X] →ₐ[ℚ] Overlap b) := by
  apply Polynomial.algHom_ext
  rw [AlgHom.comp_apply, AlgHom.comp_apply, aeval_X, aeval_X]
  exact overlapMap_X b

theorem chartProjection_transition_spec (b : Bool) :
    Spec.map (CommRingCat.ofHom (overlapMap b).toRingHom) ≫
      Spec.map (CommRingCat.ofHom (algebraMap (Chart (!b)) (Overlap (!b)))) ≫
      chartProjection (!b) =
    Spec.map (CommRingCat.ofHom (aeval (invX b) : ℚ[X] →ₐ[ℚ] Overlap b).toRingHom) := by
  unfold chartProjection
  rw [← Spec.map_comp, ← Spec.map_comp]
  exact congrArg (fun f : ℚ[X] →ₐ[ℚ] Overlap b =>
    Spec.map (CommRingCat.ofHom f.toRingHom)) (chartProjection_transition b)

end Q473.Legendre473
