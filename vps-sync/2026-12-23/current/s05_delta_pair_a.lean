import Mathlib

namespace Q473.CE74.DeltaPairA
open InnerProductSpace Module Matrix
open scoped RealInnerProductSpace

theorem gram_bound {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {n m : ℕ} (v : Fin n → E)
    (hd : finrank ℝ E = n) (hr : n ≤ 4 * m ^ 2)
    (L : ℝ) (hs : ∀ i, ‖v i‖ ≤ L) :
    |(Matrix.gram ℝ v).det| ≤ (max 1 L) ^ (8 * m ^ 2) := by
  have h : finrank ℝ E = Fintype.card (Fin n) := by simpa using hd
  let b := gramSchmidtOrthonormalBasis h v
  have hb : b.toBasis.det v = ∏ i, ⟪b i, v i⟫ :=
    gramSchmidtOrthonormalBasis_det h v
  have hu : |b.toBasis.det v| ≤ (max 1 L) ^ n := by
    rw [hb, Finset.abs_prod]
    calc
      _ ≤ ∏ _i : Fin n, max 1 L := by
        apply Finset.prod_le_prod₀
        · exact fun _ _ => abs_nonneg _
        intro i _
        exact (abs_real_inner_le_norm (b i) (v i)).trans (by
          rw [b.orthonormal.1 i, one_mul]
          exact (hs i).trans (le_max_right _ _))
      _ = _ := by simp
  have hm : (Matrix.of fun i j => b.repr (v j) i) = b.toBasis.toMatrix v := by
    ext i j
    simp [Basis.toMatrix_apply, b.coe_toBasis_repr_apply]
  rw [Matrix.gram_eq_conjTranspose_mul b v]
  try dsimp only
  rw [hm, Matrix.det_mul, Matrix.det_conjTranspose, star_trivial, abs_mul,
    ← Basis.det_apply, ← sq]
  calc
    _ ≤ ((max 1 L) ^ n) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hu _
    _ = (max 1 L) ^ (n * 2) := (pow_mul _ _ _).symm
    _ ≤ _ := pow_le_pow_right₀ (le_max_left _ _) (by omega)

end Q473.CE74.DeltaPairA
