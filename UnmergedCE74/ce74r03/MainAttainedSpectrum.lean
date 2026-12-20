import ExactJoinTerminal21AffineMaximum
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
theorem main_joint_attained_spectrum {g d : ℕ} (levi : LeviReference) (white : WhiteheadReference) 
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
    (H : ℕ) :
    ∃ (j : ℕ → Member g d),
      (∀ h, ∀ k : Member g d,
        Nat.card ↥(k.variety.fieldTorsion (solvableLayer k.K h)) ≤
          Nat.card ↥((j h).variety.fieldTorsion (solvableLayer (j h).K h))) ∧
      Set.Finite {n : ℕ | ∃ (i : Member g d) (h : ℕ), h ≤ H ∧
        Nat.card ↥(i.variety.fieldTorsion (solvableLayer i.K h)) = n} := by
  classical
  have att : ∀ h : ℕ, ∃ j : Member g d, ∀ k : Member g d,
      Nat.card ↥(k.variety.fieldTorsion (solvableLayer k.K h)) ≤
        Nat.card ↥(j.variety.fieldTorsion (solvableLayer j.K h)) := by
    intro h
    obtain ⟨j, _, _, hj⟩ := terminal21_greenberg_affine_maximum levi white analytic
      ss poincare quotients count positive cube ref hg hd A dim cmIntegral point affine h
    exact ⟨j, hj⟩
  choose j hj using att
  refine ⟨j, hj, ?_⟩
  let sizes := fun h : ℕ => Nat.card ↥((j h).variety.fieldTorsion (solvableLayer (j h).K h))
  refine (Set.finite_Iic ((Finset.range (H+1)).sup sizes)).subset ?_
  rintro n ⟨i, h, hh, rfl⟩
  exact (hj h i).trans (Finset.le_sup (f := sizes)
    (Finset.mem_range.mpr (Nat.lt_succ_of_le hh)))
end Q473Plus.Effect.RankTables
