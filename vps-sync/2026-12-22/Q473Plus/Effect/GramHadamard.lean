import Mathlib
namespace Q473Plus.Effect.RankTables
theorem gram_hadamard {r : ℕ} {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (had : ∀ w : Fin r → V, Real.sqrt |(Matrix.gram ℝ w).det| ≤ ∏ i, ‖w i‖)
    (j : (Fin r → ℤ) →+ V) (D : Matrix (Fin r) (Fin r) ℤ) :
    |(D.det : ℝ)| * Real.sqrt |(Matrix.gram ℝ (fun i : Fin r => j (Pi.single i 1))).det| ≤
      ∏ t, ‖j (fun l => D l t)‖ := by
  let w := fun i : Fin r => j (Pi.single i 1)
  let A := (Int.castRingHom ℝ).mapMatrix D
  have hc (t : Fin r) : j (fun l => D l t) = ∑ i, A i t • w i := by
    have he : (fun l => D l t) = ∑ i, D i t • (Pi.single i 1 : Fin r → ℤ) := by
      ext l
      simp [Finset.sum_apply, Pi.single_apply]
    rw [he, map_sum]
    apply Finset.sum_congr rfl
    intro i _
    change j (D i t • _) = (D i t : ℝ) • j _
    rw [map_zsmul, Int.cast_smul_eq_zsmul]
  have hg : Matrix.gram ℝ (fun t => j (fun l => D l t)) =
      A.transpose * Matrix.gram ℝ w * A := by
    ext s t
    simp only [Matrix.gram_apply, hc, sum_inner, inner_sum, real_inner_smul_left,
      real_inner_smul_right, Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro k _
    ring
  have h := had (fun t => j (fun l => D l t))
  have hd : A.det = (D.det : ℝ) := (RingHom.map_det (Int.castRingHom ℝ) D).symm
  rw [hg, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, hd,
    mul_right_comm, ← sq, abs_mul, abs_of_nonneg (sq_nonneg _),
    Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq_eq_abs] at h
  exact h
end Q473Plus.Effect.RankTables
