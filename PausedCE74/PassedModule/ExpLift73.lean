import ExpDepth69
import MatrixEmbedding66

namespace Q473Plus.Lie.Grid.Model
open NormedSpace Q473Plus.Lie.Nearby
open scoped Matrix.Norms.Operator
variable {p d : ℕ} [Fact p.Prime]

theorem exp_lift73 (n : ℕ) (hn : 2 ≤ n)
    (X u : Matrix (Fin d) (Fin d) ℤ_[p])
    (hu : exp (qpMatrix66 p d ((p : ℤ_[p]) ^ n • X)) = qpMatrix66 p d u) :
    ∃ y, u - (1 + (p : ℤ_[p]) ^ n • X) = (p : ℤ_[p]) ^ (2*n-1) • y := by
  have completeMatrix : CompleteSpace (Matrix (Fin d) (Fin d) ℚ_[p]) :=
    FiniteDimensional.complete ℚ_[p] _
  obtain ⟨y,hy⟩ := @exp_depth69 p d ‹Fact p.Prime›
    (Matrix (Fin d) (Fin d) ℚ_[p]) inferInstance inferInstance completeMatrix
    (qpMatrix66 p d) (qpMatrix66_continuous p d) n hn X
  refine ⟨y, qpMatrix66_injective p d ?_⟩
  rw [map_sub, map_add, map_one, ← hu]
  exact hy

theorem exp_unit_lift73 (n : ℕ) (hn : 2 ≤ n)
    (X : Matrix (Fin d) (Fin d) ℤ_[p]) (u : (Matrix (Fin d) (Fin d) ℤ_[p])ˣ)
    (hu : exp (qpMatrix66 p d ((p : ℤ_[p]) ^ n • X)) = qpMatrix66 p d u.val) :
    ∃ y, u.val - 1 = (p : ℤ_[p]) ^ n • (X + (p : ℤ_[p]) ^ (n-1) • y) := by
  obtain ⟨y,hy⟩ := exp_lift73 n hn X u.val hu
  refine ⟨y, ?_⟩
  rw [smul_add, ← mul_smul, ← pow_add, show n + (n-1) = 2*n-1 by omega, ← hy]
  abel

end Q473Plus.Lie.Grid.Model
