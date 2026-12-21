import Legendre473Integral
import Legendre473Two
import Legendre473ActualPairVariety
import ExactJoinTerminal19PowerCM

namespace Q473.Legendre473
open Q473Plus.Lie Q473.Variety Q473.DepthBridge Q473.Main
open CategoryTheory CategoryTheory.Limits WeierstrassCurve
open scoped Classical

local instance : terminal19Curve.IsElliptic := ⟨terminal19_curve_smooth⟩

theorem input2368_two_rational {K : Type} [Field K] [Algebra ℚ K] [CharZero K]
    (p : Option (FinitePoint K)) (ht : (2 : ℕ) • pointEquiv K p = 0) :
    pointEquiv K p = 0 ∨ ∃ x y : ℚ,
      ∃ h : (terminal19Curve.baseChange K).toAffine.Nonsingular
        (algebraMap ℚ K x) (algebraMap ℚ K y),
        pointEquiv K p = Affine.Point.some _ _ h :=
  legendre473_two_rational (pointEquiv K p) ht

theorem input2368_geometric_coordinates {K : Type} [Field K] [Algebra ℚ K]
    [CharZero K] (σ : K ≃ₐ[ℚ] K) (x y : K)
    (h : (terminal19Curve.baseChange K).toAffine.Nonsingular x y)
    (ht : (2 : ℕ) • (Affine.Point.some x y h) = 0) :
    σ x = x ∧ σ y = y := by
  obtain ⟨rfl, hx⟩ := legendre473_two_coordinates h ht
  rcases hx with rfl | rfl | rfl <;> simp [map_ofNat]

variable (plus : fieldTarget ⨯ fieldTarget ⟶ fieldTarget)
    (ha : ActualPairAddition plus)

-- Pending geometric comparison for this specific scheme and group law.
theorem input2368_power_nonCM {g : ℕ}
    (P : FinitePower (actualPairVariety plus ha) g)
    (cm_integral : ¬ NoGeometricCMFactor (actualPairVariety plus ha) →
      IsIntegral ℤ terminal19Curve.j) :
    terminal19Curve.j = (256 : ℚ) * 7 ^ 3 / 36 ∧
      NoGeometricCMFactor P.variety := by
  refine ⟨terminal19_curve_j, terminal19_power_nonCM P ?_⟩
  by_contra hcm
  exact legendre473_curve_j_not_integral (cm_integral hcm)

end Q473.Legendre473