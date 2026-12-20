import Q473Plus.Effect.HomologyMetric
import Q473Plus.Effect.RiemannAdj

namespace Q473Plus.Effect.RankTables
open Module Matrix Q473Plus.Effect.Coleman
open scoped Matrix.Norms.Frobenius

theorem geometric_trace_positive {E S : Type} [Ring E] [StarRing E]
    [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
    (op : E →+* Module.End ℝ S) (inj : Function.Injective op)
    (adj : ∀ x v w, inner ℝ (op x v) w = inner ℝ v (op (star x) w))
    (etr : E →+ ℤ) (agree : ∀ y, LinearMap.trace ℝ S (op y) = (etr y : ℝ))
    (y : E) (hy : y ≠ 0) : 0 < etr (star y * y) := by
  let b := stdOrthonormalBasis ℝ S
  let g := (LinearMap.toMatrixAlgEquiv b.toBasis).toRingEquiv.toRingHom.comp op
  have nonzero : g y ≠ 0 := by
    intro h
    apply hy
    apply inj
    apply (LinearMap.toMatrixAlgEquiv b.toBasis).injective
    rw [map_zero, map_zero]
    exact h
  have transpose : g (star y) = (g y)ᴴ := by
    change LinearMap.toMatrix b.toBasis b.toBasis (op (star y)) =
      (LinearMap.toMatrix b.toBasis b.toBasis (op y))ᴴ
    ext i j
    simp only [Matrix.conjTranspose_apply,star_trivial,LinearMap.toMatrix_apply,
      OrthonormalBasis.coe_toBasis_repr_apply,OrthonormalBasis.repr_apply_apply,
      OrthonormalBasis.coe_toBasis]
    rw [← adj,real_inner_comm]
  have positive : 0 < LinearMap.trace ℝ S (op (star y * y)) := by
    rw [LinearMap.trace_eq_matrix_trace ℝ b.toBasis]
    change 0 < (g (star y * y)).trace
    rw [map_mul,transpose,← real_frobenius]
    exact pow_pos (norm_pos_iff.mpr nonzero) 2
  rw [agree] at positive
  exact_mod_cast positive

end Q473Plus.Effect.RankTables
