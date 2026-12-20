import ExactJoinTerminal19Curve

namespace Q473Plus.Lie

theorem terminal19_curve_affine_roots (x : ℚ) :
    terminal19Curve.toAffine.Equation x 0 ↔ x = 0 ∨ x = 1 ∨ x = 3 := by
  rw [← terminal19_curve_roots x, WeierstrassCurve.Affine.equation_iff]
  simp only [terminal19Curve, WeierstrassCurve.toAffine]
  constructor <;> intro h <;> linear_combination -h

end Q473Plus.Lie
