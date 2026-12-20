import D06

namespace Q473Plus.Lie.Primes

open Matrix

/-- The integral involution in the chosen order basis preserves the
absolute determinant of the regular trace pairing. -/
theorem audit09_regular_trace_det
    {ι R : Type} [Fintype ι] [DecidableEq ι] [Ring R] [StarRing R]
    (b : Module.Basis ι ℤ R) :
    let T : Matrix ι ι ℤ := Matrix.of fun i j =>
      LinearMap.trace ℤ R (LinearMap.mul ℤ R (b i * b j))
    let S : Matrix ι ι ℤ := Matrix.of fun i j => b.repr (star (b j)) i
    (S.transpose * T).det.natAbs = T.det.natAbs := by
  classical
  intro T S
  let f : R →ₗ[ℤ] R :=
    { toFun := star
      map_add' := star_add
      map_smul' := by
        intro n x
        change star (n • x) = n • star x
        simp
        exact (Int.cast_commute n (star x)).symm.eq }
  have hf : f.comp f = LinearMap.id := by
    apply LinearMap.ext
    intro x
    exact star_star x
  have hs : S = LinearMap.toMatrix b b f := by
    ext i j
    simp only [S, Matrix.of_apply, LinearMap.toMatrix_apply]
    rfl
  have h : S * S = 1 := by
    rw [hs, ← LinearMap.toMatrix_comp, hf, LinearMap.toMatrix_id]
  have hu : S.det.natAbs * S.det.natAbs = 1 := by
    rw [← Int.natAbs_mul, ← Matrix.det_mul, h, Matrix.det_one]
    rfl
  rw [Matrix.det_mul, Matrix.det_transpose, Int.natAbs_mul,
    Nat.eq_one_of_mul_eq_one_right hu, one_mul]

end Q473Plus.Lie.Primes


