import ExactJoinTerminal19JInvariant

namespace Q473Plus.Lie

open WeierstrassCurve
open scoped Classical

local instance : terminal19Curve.IsElliptic := ⟨terminal19_curve_smooth⟩

theorem legendre473_two_coordinates {K : Type*} [Field K] [Algebra ℚ K]
    [CharZero K] {x y : K}
    (h : (terminal19Curve.baseChange K).toAffine.Nonsingular x y)
    (ht : (2 : ℕ) • (Affine.Point.some x y h) = 0) :
    y = 0 ∧ (x = 0 ∨ x = 1 ∨ x = 3) := by
  rw [two_nsmul] at ht
  have hn := neg_eq_of_add_eq_zero_left ht
  have hy : (terminal19Curve.baseChange K).toAffine.negY x y = y := by
    rw [Affine.Point.neg_some] at hn
    injection hn
  have hy0 : y = 0 := by
    simp [Affine.negY, terminal19Curve, WeierstrassCurve.baseChange,
      WeierstrassCurve.map] at hy
    linear_combination -hy / 2
  refine ⟨hy0, (terminal19_curve_roots x).mp ?_⟩
  have he := (Affine.equation_iff ..).mp h.1
  simp [hy0, terminal19Curve, WeierstrassCurve.baseChange, WeierstrassCurve.map] at he
  linear_combination -he

theorem legendre473_two_rational {K : Type*} [Field K] [Algebra ℚ K] [CharZero K]
    (P : (terminal19Curve.baseChange K).toAffine.Point) (ht : (2 : ℕ) • P = 0) :
    P = 0 ∨ ∃ x y : ℚ, ∃ h : (terminal19Curve.baseChange K).toAffine.Nonsingular
      (algebraMap ℚ K x) (algebraMap ℚ K y),
      P = Affine.Point.some _ _ h := by
  cases P with
  | zero => exact Or.inl rfl
  | some x y h =>
    right
    obtain ⟨rfl, hx⟩ := legendre473_two_coordinates h ht
    rcases hx with rfl | rfl | rfl
    · refine ⟨0, 0, ?_⟩
      simp only [map_zero]
      exact ⟨h, by trivial⟩
    · refine ⟨1, 0, ?_⟩
      simp only [map_zero, map_one]
      exact ⟨h, by trivial⟩
    · refine ⟨3, 0, ?_⟩
      simp only [map_zero, map_ofNat]
      exact ⟨h, by trivial⟩

end Q473Plus.Lie

