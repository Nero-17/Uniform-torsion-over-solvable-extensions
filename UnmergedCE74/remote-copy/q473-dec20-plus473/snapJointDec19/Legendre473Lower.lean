import ExactJoinTerminal21CoordinateMaximum
import Legendre473Integral

namespace Q473Plus.Effect.RankTables
open Q473.Main Q473.ModelBridge Q473.DepthBridge Q473.Variety Q473.PrimeBridge
open Q473.Fields Q473Plus.Lie Q473.Division Q473.GroupTheory Q473.Rank
open Q473.Polar Coleman Matrix
local instance : terminal19Curve.IsElliptic := ⟨terminal19_curve_smooth⟩

theorem legendre473_lower_all_layers {g d : ℕ} (hg : 0 < g) (hd : 0 < d)
    (analytic : GeometricUniformisation) (A : AbelianVariety ℚ)
    (c : Terminal21Coordinates A)
    (cmIntegral : ¬ NoGeometricCMFactor A → IsIntegral ℤ (algebraMap ℚ ℂ terminal19Curve.j)) :
    ∃ i : Member g d, ∀ h : ℕ,
      Nonempty ((Fin g → Fin 2 → ZMod (2 ^ (2 ^ h))) ↪
        ↥(i.variety.fieldTorsion (solvableLayer i.K h))) := by
  have dim := c.dimension analytic
  have cm : NoGeometricCMFactor A := by
    by_contra hn
    exact legendre473_curve_j_not_integral_map (cmIntegral hn)
  have base : ∀ σ : Gal ℚ, ∀ z : A.Points, (2 : ℕ) • z = 0 → σ • z = z := by
    intro σ z hz
    by_cases hzero : z = 0
    · subst z
      exact map_zero (action A σ)
    obtain ⟨x,y,eq,rfl⟩ := c.cover z hzero
    rw [two_smul, ← eq_neg_iff_add_eq_zero] at hz
    have hy := c.inj x y (-y) eq (by rw [neg_sq, eq]) (hz.trans (c.neg x y eq).symm)
    have hy0 : y = 0 := by
      have hh : 2 * y = 0 := by rw [two_mul]; exact eq_neg_iff_add_eq_zero.mp hy
      exact (mul_eq_zero.mp hh).resolve_left (by norm_num)
    subst y
    have hx := (terminal19_curve_roots x).mp (by simpa using eq.symm)
    rw [c.gal x 0 eq σ]
    let τ : AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ := σ
    change c.point (τ x) (τ 0) = c.point x 0
    rw [map_zero]
    rcases hx with rfl | rfl | rfl
    · rw [map_zero]
    · rw [map_one]
    · rw [map_ofNat]
  let comparison : IntegralComparison :=
    (analytic_from_geometric_uniformisation analytic).1.integral
  obtain ⟨P⟩ := finitePower_of_binary A (fun B =>
    binaryProduct_of_comparison A B (fun X => comparison.complex X)) g hg
  let i : Member g d := { K := ℚ, variety := P.variety
                          dimension := by rw [P.dim, dim, mul_one]
                          degree := by rw [Module.finrank_self]; exact hd
                          nonCM := terminal19_power_nonCM P cm }
  exact ⟨i, fun h => terminal19_power_embedding analytic A dim P base h⟩

end Q473Plus.Effect.RankTables
