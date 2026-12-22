import Mathlib

namespace Q473Plus.Lie

def terminal19Curve : WeierstrassCurve ℚ := ⟨0, -4, 0, 3, 0⟩

theorem terminal19_curve_invariants :
    terminal19Curve.Δ = 576 ∧ terminal19Curve.c₄ = 112 := by
  constructor <;> norm_num [terminal19Curve, WeierstrassCurve.Δ, WeierstrassCurve.c₄,
    WeierstrassCurve.b₂, WeierstrassCurve.b₄, WeierstrassCurve.b₆, WeierstrassCurve.b₈]

theorem terminal19_curve_smooth : IsUnit terminal19Curve.Δ := by
  rw [terminal19_curve_invariants.1]
  exact isUnit_iff_ne_zero.mpr (by norm_num)

theorem terminal19_curve_roots {K : Type*} [Field K] (x : K) :
    x^3 - 4*x^2 + 3*x = 0 ↔ x = 0 ∨ x = 1 ∨ x = 3 := by
  rw [show x^3 - 4*x^2 + 3*x = x*((x-1)*(x-3)) by ring]
  simp only [mul_eq_zero, sub_eq_zero]

end Q473Plus.Lie
