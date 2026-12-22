import Q473Plus.Effect.StarDisc
import Q473Plus.Effect.HomologyMetric
namespace Q473Plus.Effect.RankTables
open Matrix CornerTransport
open scoped Matrix.Norms.Frobenius RealInnerProductSpace
variable {R : Type*} [Ring R] {k : ℕ}

noncomputable def flatMatrix : Matrix (Fin k) (Fin k) ℝ →+ EuclideanSpace ℝ (Fin k × Fin k) where
  toFun M := WithLp.toLp 2 fun ij => M ij.1 ij.2
  map_zero' := by ext; rfl
  map_add' M N := by ext; rfl

theorem flatMatrix_inner (M N : Matrix (Fin k) (Fin k) ℝ) :
    ⟪flatMatrix M, flatMatrix N⟫ = (Nᴴ * M).trace := by
  rw [PiLp.inner_apply, Fintype.sum_prod_type]
  simp only [flatMatrix, AddMonoidHom.coe_mk, ZeroHom.coe_mk, PiLp.toLp_apply, Real.inner_apply,
    Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, star_trivial]
  rw [Finset.sum_comm]
  simp only [mul_comm]

theorem flatMatrix_norm (M : Matrix (Fin k) (Fin k) ℝ) :
    ‖flatMatrix M‖ = ‖M‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [← real_inner_self_eq_norm_sq,flatMatrix_inner,Coleman.real_frobenius]

theorem regular_euclidean (D : Coordinates (1 : R) k) (s : R →+ R)
    (M : R → Matrix (Fin k) (Fin k) ℝ)
    (add : ∀ x y, M (x+y) = M x + M y)
    (mul : ∀ x y, M (x*y) = M y * M x)
    (adj : ∀ x, M (s x) = (M x)ᴴ)
    (tr : ∀ x, (M x).trace = ((D.action x).trace : ℝ))
    (inj : Function.Injective M) :
    ∃ f : R →+ EuclideanSpace ℝ (Fin k × Fin k),
      (∀ x, regularPair D s x x = 0 → x = 0) ∧
      (∀ x y, (regularPair D s x y : ℝ) = ⟪f x, f y⟫) ∧
      ∀ x y, ‖f (x*y)‖ ≤ ‖f x‖ * ‖f y‖ := by
  have hz : M 0 = 0 := by simpa using (add 0 0).symm
  let m : R →+ Matrix (Fin k) (Fin k) ℝ := ⟨⟨M,hz⟩,add⟩
  refine ⟨flatMatrix.comp m,?_,?_,?_⟩
  · intro x h
    have z : ‖M x‖ ^ 2 = 0 := by
      rw [Coleman.real_frobenius,← adj,← mul,tr,← regularPair_apply,h,Int.cast_zero]
    exact inj ((norm_eq_zero.mp (sq_eq_zero_iff.mp z)).trans hz.symm)
  · intro x y
    change _ = ⟪flatMatrix (M x), flatMatrix (M y)⟫
    rw [flatMatrix_inner,← adj,← mul,tr,regularPair_apply]
  · intro x y
    change ‖flatMatrix (M (x*y))‖ ≤ ‖flatMatrix (M x)‖ * ‖flatMatrix (M y)‖
    simp only [flatMatrix_norm,mul]
    rw [mul_comm]
    exact norm_mul_le _ _
end Q473Plus.Effect.RankTables
