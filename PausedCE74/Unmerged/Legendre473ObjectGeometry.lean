import Legendre473Connected
import Legendre473Variety

noncomputable section
namespace Q473.Legendre473
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Q473.Variety

theorem legendreObject_geometry :
    GeometricallyConnected legendreObject.hom ∧
    GeometricallyReduced legendreObject.hom ∧ Smooth legendreObject.hom :=
  ⟨legendre_geometricallyConnected, legendre_geometricallyReduced, legendreToBase_smooth⟩

theorem legendreObject_triple_reduced :
    IsReduced (legendreObject ⨯ (legendreObject ⨯ legendreObject)).left := by
  haveI : GeometricallyReduced legendreObject.hom := legendreObject_geometry.2.1
  haveI : Smooth legendreObject.hom := legendreObject_geometry.2.2
  exact Law.triple_reduced legendreObject

theorem legendreObject_field_to_all [IsSeparated legendreObject.hom]
    (o : Law.Operations legendreObject) (check : Law.FieldCheck o)
    {T : Over (Spec (.of ℚ))} (x y z : T ⟶ legendreObject) :
    Law.Identities o x y z := by
  haveI := legendreObject_triple_reduced
  exact Law.all_identities o check x y z

end Q473.Legendre473
