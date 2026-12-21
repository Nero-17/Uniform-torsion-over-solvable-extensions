import Legendre473Connected
import Legendre473ProperActual
import Legendre473Variety

noncomputable section
namespace Q473.Legendre473
open CategoryTheory AlgebraicGeometry Q473.Variety

def legendreVarietyOfLaw (o : Law.Operations legendreObject)
    (check : Law.FieldCheck o) : AbelianVariety ℚ :=
  legendreVariety legendreToBase_proper
    (legendre_connected_of_charts chart_geometricallyConnected)
    legendre_geometricallyReduced o check

@[simp] theorem legendreVarietyOfLaw_obj (o : Law.Operations legendreObject)
    (check : Law.FieldCheck o) :
    (legendreVarietyOfLaw o check).obj = legendreObject := rfl

@[simp] theorem legendreVarietyOfLaw_dim (o : Law.Operations legendreObject)
    (check : Law.FieldCheck o) :
    (legendreVarietyOfLaw o check).dim = 1 := rfl

theorem legendreVarietyOfLaw_connected (o : Law.Operations legendreObject)
    (check : Law.FieldCheck o) :
    GeometricallyConnected (legendreVarietyOfLaw o check).obj.hom :=
  (legendreVarietyOfLaw o check).connected

end Q473.Legendre473
