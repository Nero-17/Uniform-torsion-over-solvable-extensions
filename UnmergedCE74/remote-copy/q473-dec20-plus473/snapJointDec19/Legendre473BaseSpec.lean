import Legendre473GlueBase
import ExactJoinTerminal21Dimension

noncomputable section
namespace Q473.Legendre473
open AlgebraicGeometry CategoryTheory Q473.Variety

def chartOver (b : Bool) : Over (Spec (.of ℚ)) :=
  Over.mk (Spec.map (CommRingCat.ofHom (algebraMap ℚ (Chart b))))

def geometricChartPoint {b : Bool} (f : Chart b →ₐ[ℚ] AlgebraicClosure ℚ) :
    geometricSpec ℚ ⟶ chartOver b :=
  Over.homMk (Spec.map (CommRingCat.ofHom f.toRingHom)) (by
    change Spec.map (CommRingCat.ofHom f.toRingHom) ≫
      Spec.map (CommRingCat.ofHom (algebraMap ℚ (Chart b))) =
      Spec.map (CommRingCat.ofHom (algebraMap ℚ (AlgebraicClosure ℚ)))
    rw [← Spec.map_comp]
    apply congrArg Spec.map
    apply CommRingCat.hom_ext
    apply RingHom.ext
    exact f.commutes)

theorem geometricChartPoint_gal {b : Bool} (f : Chart b →ₐ[ℚ] AlgebraicClosure ℚ)
    (σ : Field.absoluteGaloisGroup ℚ) :
    let τ : AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ := σ
    specAction σ ≫ geometricChartPoint f = geometricChartPoint (τ.toAlgHom.comp f) := by
  let τ : AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ := σ
  ext1
  change Spec.map (CommRingCat.ofHom τ.toAlgHom.toRingHom) ≫
    Spec.map (CommRingCat.ofHom f.toRingHom) =
    Spec.map (CommRingCat.ofHom (τ.toAlgHom.comp f).toRingHom)
  rw [← Spec.map_comp]
  rfl

theorem geometricChartSection_gal {b : Bool} (A : AbelianVariety ℚ)
    (j : chartOver b ⟶ A.obj) (f : Chart b →ₐ[ℚ] AlgebraicClosure ℚ)
    (σ : Field.absoluteGaloisGroup ℚ) :
    let τ : AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ := σ
    σ • (show A.Points from geometricChartPoint f ≫ j) =
      (show A.Points from geometricChartPoint (τ.toAlgHom.comp f) ≫ j) := by
  let τ : AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ := σ
  change specAction σ ≫ geometricChartPoint f ≫ j =
    geometricChartPoint (τ.toAlgHom.comp f) ≫ j
  rw [← Category.assoc, geometricChartPoint_gal]

end Q473.Legendre473
