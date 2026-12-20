import ExactJoinTerminal21AffineMaximum
import Mathlib.Analysis.SpecialFunctions.Log.Base
open scoped Matrix.Norms.Frobenius
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000
open Q473Plus.Exact Q473Plus.Exact.Words
namespace Q473Plus.Effect.RankTables
open Q473.Main Q473.ModelBridge Q473.DepthBridge Q473.Variety Q473.PrimeBridge
open Q473.Fields Q473Plus.Lie Q473Plus.Lie.Greenberg CornerTransport
open Q473Plus.Lie.Grid.Model
open Q473.Division Q473.GroupTheory Q473.Rank


open Q473.Polar Coleman Matrix
local instance : terminal19Curve.IsElliptic := ⟨terminal19_curve_smooth⟩
theorem main03_logarithmic_maximum {g d : ℕ} (levi : LeviReference) (white : WhiteheadReference) 
    (analytic : GeometricUniformisation) (ss : GroundSemisimplicity)
    (poincare : PoincareDecomposition) (quotients : FiniteEtaleQuotients)

    (count : ℕ → ℕ → ℕ)
    (positive : ∀ a b, ∀ j : ProductEntry a b, 0 < j.variety.dim →
      ∃ (B : AbelianVariety j.K) (_ : B.dim = j.variety.dim)
        (P : BinaryProduct j.variety B) (W : FinitePower P.variety 4),
        markedHomology W.variety (count W.variety.dim b))
    (cube : CubeMinimaReference)
    (ref : ∀ p : ℕ, [Fact p.Prime] → GradedFreeLieReferences p)
    (hg : 0 < g) (hd : 0 < d) (A : AbelianVariety ℚ)
    (dim : A.dim = 1)
    (cmIntegral : ¬ NoGeometricCMFactor A → ∃ z : ℤ, (z : ℚ) = terminal19Curve.j)
    (point : AlgebraicClosure ℚ → AlgebraicClosure ℚ → A.Points)
    (affine : ∀ z : A.Points, z ≠ 0 →
      ∃ x y : AlgebraicClosure ℚ, y^2 = x^3 - 4*x^2 + 3*x ∧ point x y = z ∧
        point x (-y) = -z ∧ (point x y = point x (-y) → y = -y) ∧
        ∀ σ : Gal ℚ, let τ : AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ := σ
                     σ • point x y = point (τ x) (τ y))
    (h : ℕ) :
    let theory := decomposition_of_references levi white
    let rank := fourthRank (fun m _ => 4*m^2)
    let tables := fourthTables (metricTables count)
    let families := fun a b => cornerCatalog (rank a b) (tables a b)
    let ranks := fun a b => (families a b).sup Sigma.fst
    let slices := fun a b => tableSlice (families a b)
    let D := catalogDisc (ranks g (d * 3 ^ ((2*g)^4))) (2*g) (slices g (d * 3 ^ ((2*g)^4)))
    let C := catalogDegree (fun a b => ranks (2*a) b) (fun a b => slices (2*a) b)
    ∃ j : Member g d,
      (2*g*2^h : ℕ) ≤ Real.logb 2 (Nat.card ↥(j.variety.fieldTorsion (solvableLayer j.K h))) ∧
      Real.logb 2 (Nat.card ↥(j.variety.fieldTorsion (solvableLayer j.K h))) ≤
        (greenberg_growthCoefficient theory C D g d * 2^h : ℕ) ∧
      ∀ k : Member g d, Nat.card ↥(k.variety.fieldTorsion (solvableLayer k.K h)) ≤
        Nat.card ↥(j.variety.fieldTorsion (solvableLayer j.K h)) := by
  intro theory rank tables families ranks slices D C
  obtain ⟨j, lower, upper, greatest⟩ := terminal21_greenberg_affine_maximum
    levi white analytic ss poincare quotients count positive cube ref hg hd A dim cmIntegral point affine h
  refine ⟨j, ?_, ?_, greatest⟩
  · have hle : (2 : ℝ)^(2*g*2^h) ≤
        (Nat.card ↥(j.variety.fieldTorsion (solvableLayer j.K h)) : ℝ) := by
      exact_mod_cast lower
    rw [Real.logb, le_div_iff₀ (Real.log_pos (by norm_num : (1 : ℝ) < 2)), ← Real.log_pow]
    exact Real.log_le_log (by positivity) hle
  · have hle : (Nat.card ↥(j.variety.fieldTorsion (solvableLayer j.K h)) : ℝ) ≤
        (2 : ℝ)^(greenberg_growthCoefficient theory C D g d * 2^h) := by
      exact_mod_cast upper
    have hp : 0 < Nat.card ↥(j.variety.fieldTorsion (solvableLayer j.K h)) :=
      lt_of_lt_of_le (by positivity) lower
    rw [Real.logb, div_le_iff₀ (Real.log_pos (by norm_num : (1 : ℝ) < 2)), ← Real.log_pow]
    exact Real.log_le_log (by exact_mod_cast hp) hle

end Q473Plus.Effect.RankTables
