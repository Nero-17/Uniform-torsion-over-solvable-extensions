import Mathlib

open AlgebraicGeometry CategoryTheory
open AlgebraicGeometry.Scheme.IdealSheafData

namespace Cartier473

/-- The ambient equations of the composite cut out the original divisor
on the embedded group, including its scheme structure. -/
theorem closed_composite_ker_pull {D X P : Scheme.{0}}
    (d : D ⟶ X) (i : X ⟶ P) [IsClosedImmersion d] [IsClosedImmersion i] :
    (d ≫ i).ker.comap i = d.ker := by
  apply le_antisymm
  · rw [← le_map_iff_comap_le, map_ker] <;> exact le_rfl
  · let J := (d ≫ i).ker.comap i
    have h : (d ≫ i).ker ≤ (J.subschemeι ≫ i).ker := by
      conv => rhs; rw [← map_ker]
      rw [le_map_iff_comap_le, ker_subschemeι] <;> exact le_rfl
    let g := IsClosedImmersion.lift (d ≫ i) (J.subschemeι ≫ i) h
    have e : g ≫ d = J.subschemeι := by
      apply (cancel_mono i).mp
      rw [Category.assoc]
      exact IsClosedImmersion.lift_fac (d ≫ i) (J.subschemeι ≫ i) h
    have hk := g.le_ker_comp d
    rw [e, ker_subschemeι] at hk
    exact hk

end Cartier473


