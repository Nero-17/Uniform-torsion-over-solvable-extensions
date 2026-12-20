import Legendre473BaseEquiv
import Legendre473BaseJoin

noncomputable section
namespace Q473.Legendre473
open CategoryTheory AlgebraicGeometry Q473.Variety Q473Plus.Lie

def chartInclusion (b : Bool) : chartOver b ⟶ fieldTarget :=
  Over.homMk (legendreIn b) (legendreIn_toBase b)

def pointIdentification (A : AbelianVariety ℚ) (i : fieldTarget ≅ A.obj) :
    Option (FinitePoint (AlgebraicClosure ℚ)) ≃ A.Points :=
  (fieldPointEquiv (AlgebraicClosure ℚ)).trans
    (Iso.homCongr (Iso.refl (geometricSpec ℚ)) i)

theorem pointIdentification_some (A : AbelianVariety ℚ) (i : fieldTarget ≅ A.obj)
    (p : FinitePoint (AlgebraicClosure ℚ)) :
    pointIdentification A i (some p) = (show A.Points from
      geometricChartPoint ((finiteEquiv (AlgebraicClosure ℚ)).symm p) ≫
        chartInclusion false ≫ i.hom) := by
  change 𝟙 (geometricSpec ℚ) ≫
      (geometricChartPoint ((finiteEquiv (AlgebraicClosure ℚ)).symm p) ≫
        chartInclusion false) ≫ i.hom = _
  rw [Category.id_comp, Category.assoc]

def terminalCoordinates (A : AbelianVariety ℚ) (i : fieldTarget ≅ A.obj)
    (hzero : pointIdentification A i none = 0)
    (hneg : ∀ p, pointIdentification A i (some (FinitePoint.flip p)) =
      -pointIdentification A i (some p)) :
    Terminal21Coordinates A :=
  chartCoordinates (chartInclusion false ≫ i.hom)
    (pointIdentification A i) (pointIdentification_some A i) hzero hneg

end Q473.Legendre473
