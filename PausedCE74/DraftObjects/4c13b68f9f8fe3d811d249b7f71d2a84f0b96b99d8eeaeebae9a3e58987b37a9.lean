import Legendre473BaseEquiv
import Legendre473BasePoint
import Legendre473Variety

noncomputable section
namespace Q473.Legendre473
open CategoryTheory AlgebraicGeometry Q473.Variety Q473Plus.Lie
open scoped Classical

local instance : terminal19Curve.IsElliptic := ⟨terminal19_curve_smooth⟩

def actualFieldEquiv (L : Type) [Field L] [Algebra ℚ L] [CharZero L] :
    (fieldSource L ⟶ legendreObject) ≃ (terminal19Curve.baseChange L).toAffine.Point :=
  (fieldPointEquiv L).symm.trans (pointEquiv L)

def actualPointGroup (L : Type) [Field L] [Algebra ℚ L] [CharZero L] :
    AddCommGroup (terminal19Curve.baseChange L).toAffine.Point := inferInstance

set_option backward.isDefEq.respectTransparency false in
theorem actualFieldCheck (o : Law.Operations legendreObject)
    (hz : ∀ (L : Type) [Field L] [Algebra ℚ L] [CharZero L],
      letI := actualPointGroup L
      actualFieldEquiv L (o.zero (fieldSource L)) = 0)
    (hn : ∀ (L : Type) [Field L] [Algebra ℚ L] [CharZero L]
      (x : fieldSource L ⟶ legendreObject),
      letI := actualPointGroup L
      actualFieldEquiv L (o.neg x) = -actualFieldEquiv L x)
    (ha : ∀ (L : Type) [Field L] [Algebra ℚ L] [CharZero L]
      (x y : fieldSource L ⟶ legendreObject),
      letI := actualPointGroup L
      actualFieldEquiv L (o.add x y) = actualFieldEquiv L x + actualFieldEquiv L y) :
    Law.FieldCheck o := by
  intro L inst s
  obtain ⟨r, rfl⟩ := Spec.map_surjective s
  letI : Algebra ℚ L := r.hom.toAlgebra
  letI : CharZero L := ⟨by
    intro m n h
    apply Nat.cast_injective (R := ℚ)
    apply (algebraMap ℚ L).injective
    simpa only [map_natCast] using h⟩
  exact ⟨_, actualPointGroup L,
    actualFieldEquiv L, (actualFieldEquiv L).injective, hz L, hn L, ha L⟩

end Q473.Legendre473



