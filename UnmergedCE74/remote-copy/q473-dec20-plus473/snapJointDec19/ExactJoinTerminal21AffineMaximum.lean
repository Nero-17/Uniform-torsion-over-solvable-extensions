import ExactJoinTerminal21CurveMaximum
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
theorem terminal21_greenberg_affine_maximum {g d : ℕ} (levi : LeviReference) (white : WhiteheadReference) 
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
      2 ^ (2*g*2^h) ≤ Nat.card ↥(j.variety.fieldTorsion (solvableLayer j.K h)) ∧
      Nat.card ↥(j.variety.fieldTorsion (solvableLayer j.K h)) ≤
        2^(greenberg_growthCoefficient theory C D g d * 2^h) ∧
      ∀ k : Member g d, Nat.card ↥(k.variety.fieldTorsion (solvableLayer k.K h)) ≤
        Nat.card ↥(j.variety.fieldTorsion (solvableLayer j.K h)) := by
  refine terminal21_greenberg_curve_maximum levi white analytic ss poincare quotients
    count positive cube ref hg hd A dim cmIntegral (fun x => point x 0) ?_ h
  intro z hz hn
  obtain ⟨x,y,eq,p,neg,inj,gal⟩ := affine z hn
  have hneg : z = -z := eq_neg_of_add_eq_zero_left (by simpa only [two_smul] using hz)
  have hy : y = -y := inj (p.trans (hneg.trans neg.symm))
  have yz : y = 0 := by
    have hh : 2 * y = 0 := by rw [two_mul]; exact eq_neg_iff_add_eq_zero.mp hy
    exact (mul_eq_zero.mp hh).resolve_left (by norm_num)
  subst y
  refine ⟨x, by simpa using eq.symm, p, ?_⟩
  intro σ
  let τ : AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ := σ
  exact (gal σ).trans (congrArg (point (τ x)) (map_zero τ))
#print axioms terminal21_greenberg_affine_maximum
end Q473Plus.Effect.RankTables
