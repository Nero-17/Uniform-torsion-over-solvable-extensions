import Legendre473Law
import Legendre473LawTriple
import Legendre473SmoothGlued
import Legendre473Dim
import Q473.Variety.Basic

noncomputable section
namespace Q473.Legendre473
open CategoryTheory AlgebraicGeometry Q473.Variety

abbrev legendreObject : Over (Spec (.of ℚ)) := Over.mk legendreToBase

set_option backward.isDefEq.respectTransparency false in
def legendreVariety (proper : IsProper legendreToBase)
    (connected : GeometricallyConnected legendreToBase)
    (reduced : GeometricallyReduced legendreToBase)
    (o : Law.Operations legendreObject) (check : Law.FieldCheck o) :
    AbelianVariety ℚ := by
  letI : IsProper legendreObject.hom := proper
  letI : GeometricallyReduced legendreObject.hom := reduced
  letI : Smooth legendreObject.hom := legendreToBase_smooth
  letI := Law.triple_reduced legendreObject
  exact {
    obj := legendreObject
    smooth := legendreToBase_smooth
    proper := proper
    connected := connected
    dim := 1
    dim_eq := by simpa using legendre_dim
    groupLaw := Law.naturalGroup o check
    natural := fun u x y => Law.natural o check u x y }

end Q473.Legendre473
