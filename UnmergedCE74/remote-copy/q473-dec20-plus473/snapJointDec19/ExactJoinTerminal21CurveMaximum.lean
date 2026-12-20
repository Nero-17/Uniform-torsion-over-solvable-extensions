import ExactJoinTerminal19PowerMaximum
import ExactJoinTerminal19JInvariant
import ExactJoinLie19Reutenauer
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
theorem terminal21_greenberg_curve_maximum {g d : ℕ} (levi : LeviReference) (white : WhiteheadReference) 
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
    (point : AlgebraicClosure ℚ → A.Points)
    (coords : ∀ z : A.Points, (2 : ℕ) • z = 0 → z ≠ 0 →
      ∃ x : AlgebraicClosure ℚ, x^3 - 4*x^2 + 3*x = 0 ∧ point x = z ∧
        ∀ σ : Gal ℚ, σ • point x = point ((show AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ from σ) x))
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
      2 ^ (2*g*2^h) ≤ Nat.card ↥(j.variety.fieldTorsion (solvableLayer j.K h)) ∧
      Nat.card ↥(j.variety.fieldTorsion (solvableLayer j.K h)) ≤
        2^(greenberg_growthCoefficient theory C D g d * 2^h) ∧
      ∀ k : Member g d, Nat.card ↥(k.variety.fieldTorsion (solvableLayer k.K h)) ≤
        Nat.card ↥(j.variety.fieldTorsion (solvableLayer j.K h)) := by
  have cm : NoGeometricCMFactor A := by
    by_contra hc
    exact terminal19_curve_j_not_integer (cmIntegral hc)
  have base : ∀ σ : Gal ℚ, ∀ z : A.Points, (2 : ℕ) • z = 0 → σ • z = z := by
    intro σ z hz
    by_cases hzero : z = 0
    · subst z
      exact map_zero (action A σ)
    obtain ⟨x,hx,rfl,he⟩ := coords z hz hzero
    rw [he σ]
    apply congrArg point
    let τ : AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ := σ
    change τ x = x
    rcases (terminal19_curve_roots x).mp hx with rfl | rfl | rfl
    · exact map_zero τ
    · exact map_one τ
    · exact map_ofNat τ 3
  exact terminal19_greenberg_power_maximum levi white analytic ss poincare quotients
    count positive cube (fun p _ => (ref p).toFreeLie) hg hd A dim cm base h
#print axioms terminal21_greenberg_curve_maximum
end Q473Plus.Effect.RankTables

