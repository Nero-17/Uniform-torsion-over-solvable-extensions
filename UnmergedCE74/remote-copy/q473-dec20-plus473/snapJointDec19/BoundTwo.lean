import BoundRoots

namespace Q473Plus.Lie

open WeierstrassCurve.Affine

theorem terminal19_curve_two_torsion (x : ℚ) (hx : x = 0 ∨ x = 1 ∨ x = 3) :
    ∃ h : terminal19Curve.toAffine.Nonsingular x 0,
      Point.some x 0 h ≠ 0 ∧ -Point.some x 0 h = Point.some x 0 h ∧
      Point.some x 0 h + Point.some x 0 h = 0 := by
  have h : terminal19Curve.toAffine.Nonsingular x 0 := by
    rw [nonsingular_iff]
    refine ⟨(terminal19_curve_affine_roots x).mpr hx, ?_⟩
    rcases hx with rfl | rfl | rfl <;>
      norm_num [terminal19Curve, WeierstrassCurve.toAffine]
  have hy : terminal19Curve.toAffine.negY x 0 = 0 := by
    change -(0 : ℚ) - 0 * x - 0 = 0
    ring
  refine ⟨h, Point.some_ne_zero h, ?_, Point.add_self_of_Y_eq hy.symm⟩
  rw [Point.neg_some, Point.some.injEq]
  exact ⟨rfl, hy⟩

end Q473Plus.Lie
