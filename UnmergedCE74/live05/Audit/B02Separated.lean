import Legendre473ObjectGeometry
import Legendre473ProperActual

namespace Q473.Legendre473
open CategoryTheory AlgebraicGeometry Q473.Variety

theorem b02_field_to_all (o : Law.Operations legendreObject) (check : Law.FieldCheck o)
    {T : Over (Spec (.of ℚ))} (x y z : T ⟶ legendreObject) :
    Law.Identities o x y z := by
  haveI : IsProper legendreObject.hom := legendreToBase_proper
  exact legendreObject_field_to_all o check x y z

end Q473.Legendre473
