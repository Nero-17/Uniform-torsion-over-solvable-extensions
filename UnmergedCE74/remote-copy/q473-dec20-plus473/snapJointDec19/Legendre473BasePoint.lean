import Legendre473BaseCharts
import Legendre473Two

namespace Q473.Legendre473

open Q473Plus.Lie WeierstrassCurve
open scoped Classical

local instance : terminal19Curve.IsElliptic := ⟨terminal19_curve_smooth⟩

abbrev FinitePoint (K : Type*) [Field K] :=
  {p : K × K // p.2 ^ 2 = p.1 ^ 3 - 4 * p.1 ^ 2 + 3 * p.1}

noncomputable def infinityPoint {K : Type*} [Field K] (u v : K)
    (h : v ^ 2 = u * (1 - u) * (1 - 3 * u)) : Option (FinitePoint K) :=
  if hu : u = 0 then none
  else some ⟨(1 / u, v / u ^ 2), legendre473_chart_backward u v hu h⟩

theorem finitePoint_iff {K : Type*} [Field K] [Algebra ℚ K] [CharZero K] (x y : K) :
    (terminal19Curve.baseChange K).toAffine.Nonsingular x y ↔
      y ^ 2 = x ^ 3 - 4 * x ^ 2 + 3 * x := by
  have hd : (terminal19Curve.baseChange K).Δ ≠ 0 := by
    unfold WeierstrassCurve.baseChange
    rw [WeierstrassCurve.map_Δ]
    exact (terminal19_curve_smooth.map (algebraMap ℚ K)).ne_zero
  rw [← Affine.equation_iff_nonsingular_of_Δ_ne_zero hd, Affine.equation_iff]
  simp [terminal19Curve, WeierstrassCurve.baseChange, WeierstrassCurve.map]
  <;> ring_nf

noncomputable def pointEquiv (K : Type*) [Field K] [Algebra ℚ K] [CharZero K] :
    Option (FinitePoint K) ≃ (terminal19Curve.baseChange K).toAffine.Point where
  toFun
    | none => .zero
    | some p => .some p.val.1 p.val.2 ((finitePoint_iff _ _).mpr p.property)
  invFun
    | .zero => none
    | .some x y h => some ⟨(x, y), (finitePoint_iff x y).mp h⟩
  left_inv p := by cases p <;> rfl
  right_inv p := by cases p <;> rfl

end Q473.Legendre473
