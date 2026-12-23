import Mathlib

namespace Q473.Central1205

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

def scalar (a : Kˣ) : V ≃ₗ[K] V where
  toFun x := (a : K) • x
  invFun x := (↑(a⁻¹) : K) • x
  left_inv x := by simp [smul_smul]
  right_inv x := by simp [smul_smul]
  map_add' x y := smul_add _ _ _
  map_smul' c x := smul_comm _ _ _

theorem central (a : Kˣ) (X : V ≃ₗ[K] V) : scalar a * X = X * scalar a := by
  ext v
  change (a : K) • X v = X ((a : K) • v)
  exact (map_smul X _ _).symm

theorem cancelLeft (a : Kˣ) (X Y : V ≃ₗ[K] V) :
    (scalar a * X) * Y * (scalar a * X)⁻¹ * Y⁻¹ = X * Y * X⁻¹ * Y⁻¹ := by
  rw [mul_inv_rev, mul_assoc (scalar a) X Y, ← mul_assoc _ X⁻¹,
    mul_assoc (scalar a) (X * Y) X⁻¹, central a (X * Y * X⁻¹)]
  group

theorem swap (X Y : V ≃ₗ[K] V) :
    Y * X * Y⁻¹ * X⁻¹ = (X * Y * X⁻¹ * Y⁻¹)⁻¹ := by group

theorem invariant (a b : Kˣ) (X Y : V ≃ₗ[K] V) :
    (scalar a * X) * (scalar b * Y) * (scalar a * X)⁻¹ * (scalar b * Y)⁻¹ =
      X * Y * X⁻¹ * Y⁻¹ := by
  rw [cancelLeft, swap (scalar b * Y) X, cancelLeft, ← swap Y X]

end Q473.Central1205
