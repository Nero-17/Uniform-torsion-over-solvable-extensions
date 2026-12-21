import Legendre473AddField
import Legendre473SumPairOpen

namespace Q473.Legendre473

open Q473Plus.Lie WeierstrassCurve
open scoped Classical

variable {K : Type} [Field K] [Algebra ℚ K] [CharZero K]

private theorem diagonal_transport {W : Affine K} {a c u v : K}
    (h : W.Nonsingular a c) (hx : a = u) (hy : c = v) :
    ∃ h' : W.Nonsingular u v, Affine.Point.some a c h = Affine.Point.some u v h' := by
  subst u v
  exact ⟨h, rfl⟩

theorem diagonal_point_add (p : FinitePoint K) (hc : p.val.2 ≠ 0)
    (m : K) (hm : (p.val.2 + p.val.2) * m = cubicDifference p.val.1 p.val.1) :
    ∃ q : FinitePoint K,
      q.val.1 = m ^ 2 + 4 - 2 * p.val.1 ∧
      q.val.2 = m * (p.val.1 - q.val.1) - p.val.2 ∧
      pointEquiv K (some p) + pointEquiv K (some p) = pointEquiv K (some q) := by
  rcases p with ⟨⟨a,c⟩, hp⟩
  change c ≠ 0 at hc
  change (c + c) * m = cubicDifference a a at hm
  rw [cubicDifference_diag] at hm
  have h := (finitePoint_iff a c).mpr hp
  have hn : c ≠ (terminal19Curve.baseChange K).toAffine.negY a c := by
    intro he
    simp [Affine.negY, terminal19Curve, WeierstrassCurve.baseChange,
      WeierstrassCurve.map] at he
    apply hc
    linear_combination he / 2
  have hs : (terminal19Curve.baseChange K).toAffine.slope a a c c = m := by
    rw [Affine.slope_of_Y_ne rfl hn]
    apply (div_eq_iff (sub_ne_zero.mpr hn)).mpr
    simp [Affine.negY, terminal19Curve, WeierstrassCurve.baseChange, WeierstrassCurve.map]
    linear_combination -hm
  let u := m ^ 2 + 4 - 2 * a
  let v := m * (a - u) - c
  have hadd : ∃ h' : (terminal19Curve.baseChange K).toAffine.Nonsingular u v,
      Affine.Point.some a c h + Affine.Point.some a c h = Affine.Point.some u v h' := by
    rw [Affine.Point.add_some (h₁ := h) (h₂ := h) (fun he => hn he.2)]
    apply diagonal_transport
    · rw [hs]
      simp [Affine.addX, terminal19Curve, WeierstrassCurve.baseChange, WeierstrassCurve.map, u]
      <;> ring
    · rw [hs]
      simp [Affine.addY, Affine.negY, Affine.negAddY, Affine.addX, terminal19Curve,
        WeierstrassCurve.baseChange, WeierstrassCurve.map, u, v]
      <;> ring
  obtain ⟨h', he⟩ := hadd
  exact ⟨⟨(u,v), (finitePoint_iff u v).mp h'⟩, rfl, rfl, he⟩

theorem diagonal_point_double (p : FinitePoint K) (hc : p.val.2 ≠ 0) :
    let m := (3 * p.val.1 ^ 2 - 8 * p.val.1 + 3) / (2 * p.val.2)
    ∃ q : FinitePoint K,
      q.val.1 = m ^ 2 + 4 - 2 * p.val.1 ∧
      q.val.2 = m * (p.val.1 - q.val.1) - p.val.2 ∧
      pointEquiv K (some p) + pointEquiv K (some p) = pointEquiv K (some q) := by
  apply diagonal_point_add p hc
  rw [← two_mul, cubicDifference_diag, mul_comm (2 * p.val.2),
    div_mul_cancel₀ _ (mul_ne_zero two_ne_zero hc)]

end Q473.Legendre473
