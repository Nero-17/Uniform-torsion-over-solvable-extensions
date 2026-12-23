import Mathlib

namespace Q473.CE74.GramTransport

variable {M I J : Type*} [AddCommGroup M] [Module ℤ M]
  [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]

def gram (B : M →ₗ[ℤ] M →ₗ[ℤ] ℤ) (v : I → M) : Matrix I I ℤ :=
  Matrix.of fun i j => B (v i) (v j)

theorem divides (B : M →ₗ[ℤ] M →ₗ[ℤ] ℤ)
    (b : Module.Basis I ℤ M) (c : Module.Basis J ℤ M) :
    (gram B b).det.natAbs ∣ (gram B c).det.natAbs := by
  let e : I ≃ J := Fintype.equivOfCardEq
    ((Module.finrank_eq_card_basis b).symm.trans (Module.finrank_eq_card_basis c))
  let v : I → M := fun i => c (e i)
  let d := c.reindex e.symm
  let A := b.toMatrix d
  have reindex : (gram B v).det = (gram B c).det := by
    change ((gram B c).submatrix e e).det = _
    exact Matrix.det_submatrix_equiv_self e (gram B c)
  have factor : gram B v = A.transpose * (gram B b * A) := by
    have hv : gram B v = LinearMap.BilinForm.toMatrix d B := by
      ext i j
      rw [LinearMap.BilinForm.toMatrix_apply]
      simp [gram, d, v, Module.Basis.reindex_apply]
    have hb : gram B b = LinearMap.BilinForm.toMatrix b B := by
      ext i j
      rw [LinearMap.BilinForm.toMatrix_apply]
      rfl
    rw [hv, hb, ← Matrix.mul_assoc]
    exact (LinearMap.BilinForm.toMatrix_mul_basis_toMatrix b d B).symm
  rw [← reindex, factor, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose,
    Int.natAbs_mul, Int.natAbs_mul]
  exact dvd_mul_of_dvd_right (dvd_mul_right _ _) _

theorem gram_abs_eq (B : M →ₗ[ℤ] M →ₗ[ℤ] ℤ)
    (b : Module.Basis I ℤ M) (c : Module.Basis J ℤ M) :
    |(gram B b).det| = |(gram B c).det| := by
  have h := Nat.dvd_antisymm (divides B b c) (divides B c b)
  simpa using congrArg (fun n : ℕ => (n : ℤ)) h

end Q473.CE74.GramTransport
