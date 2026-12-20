import Legendre473Variety
import Legendre473AddPair

noncomputable section
namespace Q473.Legendre473
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Q473.Variety

set_option backward.isDefEq.respectTransparency false in
theorem legendre_pair_associativity
    (proper : IsProper legendreToBase)
    (reduced : GeometricallyReduced legendreToBase)
    (plus : legendreObject ⨯ legendreObject ⟶ legendreObject)
    (inv : legendreObject ⟶ legendreObject)
    (origin : ⊤_ (Over (Spec (.of ℚ))) ⟶ legendreObject)
    (check : Law.FieldCheck (pairOperations plus inv origin))
    {T : Over (Spec (.of ℚ))} (x y z : T ⟶ legendreObject) :
    prod.lift (prod.lift x y ≫ plus) z ≫ plus =
      prod.lift x (prod.lift y z ≫ plus) ≫ plus := by
  let _ : IsProper legendreObject.hom := proper
  let _ : GeometricallyReduced legendreObject.hom := reduced
  let _ : Smooth legendreObject.hom := legendreToBase_smooth
  let _ := Law.triple_reduced legendreObject
  exact (Law.all_identities (pairOperations plus inv origin) check x y z).1

end Q473.Legendre473
