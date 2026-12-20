import Legendre473ConnectedVariety
import Legendre473ActualFieldCheck
import Legendre473BaseTerminal

noncomputable section
namespace Q473.Legendre473
open CategoryTheory AlgebraicGeometry Q473.Variety Q473Plus.Lie
open scoped Classical
local instance : terminal19Curve.IsElliptic := ⟨terminal19_curve_smooth⟩

set_option backward.isDefEq.respectTransparency false in
theorem connected_curve_of_field_operations (o : Law.Operations legendreObject)
    (hz : ∀ (L : Type) [Field L] [Algebra ℚ L] [CharZero L],
      actualFieldEquiv L (o.zero (fieldSource L)) = 0)
    (hn : ∀ (L : Type) [Field L] [Algebra ℚ L] [CharZero L]
      (x : fieldSource L ⟶ legendreObject),
      actualFieldEquiv L (o.neg x) = -actualFieldEquiv L x)
    (ha : ∀ (L : Type) [Field L] [Algebra ℚ L] [CharZero L]
      (x y : fieldSource L ⟶ legendreObject),
      actualFieldEquiv L (o.add x y) = actualFieldEquiv L x + actualFieldEquiv L y) :
    ∃ A : AbelianVariety ℚ, A = legendreVarietyOfLaw o (actualFieldCheck o hz hn ha) ∧
      A.dim = 1 ∧ GeometricallyConnected A.obj.hom ∧
      Nonempty (Option (FinitePoint (AlgebraicClosure ℚ)) ≃ A.Points) := by
  let check := actualFieldCheck o hz hn ha
  let A := legendreVarietyOfLaw o check
  have i : fieldTarget ≅ A.obj := Iso.refl fieldTarget
  exact ⟨A, rfl, legendreVarietyOfLaw_dim o check,
    legendreVarietyOfLaw_connected o check, ⟨pointIdentification A i⟩⟩

end Q473.Legendre473
