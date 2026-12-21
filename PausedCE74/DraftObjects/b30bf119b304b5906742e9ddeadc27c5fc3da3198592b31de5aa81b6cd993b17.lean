import Legendre473BasePoint

namespace Q473.Legendre473

open Q473Plus.Lie WeierstrassCurve

open scoped Classical

local instance : terminal19Curve.IsElliptic := ⟨terminal19_curve_smooth⟩

theorem chart_two_iff {K : Type*} [Field K] [Algebra ℚ K] [CharZero K]
    (p : FinitePoint K) :
    (2 : ℕ) • (pointEquiv K (some p)) = 0 ↔
      p.val.2 = 0 ∧ (p.val.1 = 0 ∨ p.val.1 = 1 ∨ p.val.1 = 3) := by
  rcases p with ⟨⟨x, y⟩, he⟩
  change (2 : ℕ) • (Affine.Point.some x y ((finitePoint_iff x y).mpr he)) = 0 ↔
    y = 0 ∧ (x = 0 ∨ x = 1 ∨ x = 3)
  constructor
  · exact legendre473_two_coordinates _
  · rintro ⟨rfl, _⟩
    have hn : -(Affine.Point.some x 0 ((finitePoint_iff x 0).mpr he)) =
        Affine.Point.some x 0 ((finitePoint_iff x 0).mpr he) := by
      rw [Affine.Point.neg_some]
      simp [Affine.negY, terminal19Curve, WeierstrassCurve.baseChange,
        WeierstrassCurve.map]
    rw [two_nsmul]
    simpa only [hn] using
      neg_add_cancel (Affine.Point.some x 0 ((finitePoint_iff x 0).mpr he))

end Q473.Legendre473

