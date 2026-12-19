import Q473Plus.Effect.RightRegular

namespace Q473Plus.Lie.Primes
open Q473Plus.Effect.CornerTransport Module

private theorem disc_eq {R : Type} [Ring R] {m k : ℕ}
    (b : Basis (Fin m) ℤ R) (c : Basis (Fin k) ℤ R) (T : LinearMap.BilinForm ℤ R) :
    (LinearMap.BilinForm.toMatrix b T).det.natAbs =
      (LinearMap.BilinForm.toMatrix c T).det.natAbs := by
  have hmk : m = k := by simpa using Fintype.card_congr (b.indexEquiv c)
  subst k
  have hmul := congrArg Matrix.det (b.toMatrix_mul_toMatrix_flip c)
  rw [Matrix.det_mul, Matrix.det_one] at hmul
  have hone : (b.toMatrix c).det.natAbs = 1 :=
    Nat.eq_one_of_dvd_one ⟨(c.toMatrix b).det.natAbs, by rw [← Int.natAbs_mul, hmul]; rfl⟩
  rw [← LinearMap.BilinForm.toMatrix_mul_basis_toMatrix b c T, Matrix.det_mul,
    Matrix.det_mul, Matrix.det_transpose, Int.natAbs_mul, Int.natAbs_mul, hone, one_mul, mul_one]

theorem finBasis_disc_le {R : Type} [Ring R] [Module.Free ℤ R] [Module.Finite ℤ R]
    {k n : ℕ} (D : Coordinates (1:R) k) (f : R →+* Matrix (Fin n) (Fin n) ℤ) :
    (Matrix.of fun s t => (f (Module.finBasis ℤ R s) * f (Module.finBasis ℤ R t)).trace).det.natAbs ≤
      (Matrix.of fun s t => (f (basisElement D s) * f (basisElement D t)).trace).det.natAbs := by
  let e : R ≃ₗ[ℤ] (Fin k → ℤ) :=
    { toFun := D.encode
      invFun := D.decode
      left_inv := fun x => (D.project x).trans (one_mul x)
      right_inv := D.roundtrip
      map_add' := map_add D.encode
      map_smul' := fun z x => map_zsmul D.encode z x }
  let T : LinearMap.BilinForm ℤ R :=
    { toFun := fun x =>
        { toFun := fun y => (f x * f y).trace
          map_add' := by intros; rw [map_add, mul_add, Matrix.trace_add]
          map_smul' := by
            intro z y
            change (f x * f (z • y)).trace = z • (f x * f y).trace
            rw [map_zsmul, mul_smul_comm, Matrix.trace_smul] }
      map_add' := by intros; ext; simp [add_mul]
      map_smul' := by
        intro z x
        ext y
        change (f (z • x) * f y).trace = z • (f x * f y).trace
        rw [map_zsmul, smul_mul_assoc, Matrix.trace_smul] }
  have h := disc_eq (Module.finBasis ℤ R) (Basis.ofEquivFun e) T
  have hc : (Basis.ofEquivFun e : Fin k → R) = basisElement D := by
    rw [Basis.coe_ofEquivFun]
    rfl
  have hm : LinearMap.BilinForm.toMatrix (Basis.ofEquivFun e) T =
      Matrix.of fun s t => (f (basisElement D s) * f (basisElement D t)).trace := by
    ext i j
    rw [LinearMap.BilinForm.toMatrix_apply, hc]
    rfl
  have hb : LinearMap.BilinForm.toMatrix (Module.finBasis ℤ R) T =
      Matrix.of fun s t => (f (Module.finBasis ℤ R s) * f (Module.finBasis ℤ R t)).trace := by
    ext i j
    rw [LinearMap.BilinForm.toMatrix_apply]
    rfl
  rw [hm, hb] at h
  exact h.le
end Q473Plus.Lie.Primes
