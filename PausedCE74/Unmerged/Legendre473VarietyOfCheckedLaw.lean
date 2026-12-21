import Legendre473ProperActual
import Legendre473Connected
import Legendre473Variety

noncomputable section
namespace Q473.Legendre473
open AlgebraicGeometry Q473.Variety

/-- The glued curve with the geometric hypotheses supplied by its two charts. -/
def legendreVarietyOfCheckedLaw (o : Law.Operations legendreObject)
    (check : Law.FieldCheck o) : AbelianVariety ℚ :=
  legendreVariety legendreToBase_proper legendre_geometricallyConnected
    legendre_geometricallyReduced o check

theorem legendreVarietyOfCheckedLaw_obj (o : Law.Operations legendreObject)
    (check : Law.FieldCheck o) :
    (legendreVarietyOfCheckedLaw o check).obj = legendreObject := rfl

theorem legendreVarietyOfCheckedLaw_dim (o : Law.Operations legendreObject)
    (check : Law.FieldCheck o) :
    (legendreVarietyOfCheckedLaw o check).dim = 1 := rfl

end Q473.Legendre473
