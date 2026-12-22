import ExactJoinTerminal19Curve
import ExactJoinTerminal19Legendre
namespace Q473Plus.Lie

local instance : terminal19Curve.IsElliptic := ⟨terminal19_curve_smooth⟩

theorem terminal19_curve_j :
    terminal19Curve.j = (256 : ℚ) * 7 ^ 3 / 36 := by
  unfold WeierstrassCurve.j
  simp only [Units.val_inv_eq_inv_val]
  change (terminal19Curve.Δ)⁻¹ * terminal19Curve.c₄ ^ 3 = _
  rw [terminal19_curve_invariants.1, terminal19_curve_invariants.2]
  norm_num

theorem terminal19_curve_j_not_integer : ¬ ∃ z : ℤ, (z : ℚ) = terminal19Curve.j := by
  rw [terminal19_curve_j]
  exact terminal19_j_nonintegral

end Q473Plus.Lie
