import Mathlib
import ExactJoinTerminal19JInvariant

namespace Q473.Legendre473

open Q473Plus.Lie WeierstrassCurve
open scoped Classical

private theorem transport_some {K : Type*} [Field K] {W : Affine K}
    {x y u v : K} (h : W.Nonsingular x y) (hx : x = u) (hy : y = v) :
    ∃ h' : W.Nonsingular u v, Affine.Point.some x y h = Affine.Point.some u v h' := by
  subst u v
  exact ⟨h, rfl⟩

theorem secant_add_some {K : Type*} [Field K] [Algebra ℚ K] [CharZero K]
    {x₁ y₁ x₂ y₂ s u v : K}
    (h₁ : (terminal19Curve.baseChange K).toAffine.Nonsingular x₁ y₁)
    (h₂ : (terminal19Curve.baseChange K).toAffine.Nonsingular x₂ y₂)
    (hx : x₁ ≠ x₂) (hs : s = (y₁ - y₂) / (x₁ - x₂))
    (hu : u = s ^ 2 + 4 - x₁ - x₂) (hv : v = s * (x₁ - u) - y₁) :
    ∃ h : (terminal19Curve.baseChange K).toAffine.Nonsingular u v,
      Affine.Point.some _ _ h₁ + Affine.Point.some _ _ h₂ = Affine.Point.some u v h := by
  rw [Affine.Point.add_some (h₁ := h₁) (h₂ := h₂) (fun he => hx he.1)]
  apply transport_some
  · rw [Affine.slope_of_X_ne hx, ← hs, hu]
    simp [Affine.addX, terminal19Curve, WeierstrassCurve.baseChange, WeierstrassCurve.map]
  · rw [Affine.slope_of_X_ne hx, ← hs, hv, hu]
    simp [Affine.addY, Affine.negY, Affine.negAddY, Affine.addX, terminal19Curve,
      WeierstrassCurve.baseChange, WeierstrassCurve.map]
    ring

end Q473.Legendre473
