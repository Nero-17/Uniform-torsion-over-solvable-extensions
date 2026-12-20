import TowerRingChart
namespace Q473Plus.Cad
variable {R : Type*} [GroupWithZero R]
noncomputable def towerOrd (v : Rˣ →* Multiplicative ℤ) (x : R) : ℤ := by
  classical
  exact if h : x = 0 then 0 else (v (Units.mk0 x h)).toAdd

theorem towerOrd_mul (v : Rˣ →* Multiplicative ℤ) {x y : R} (hx : x ≠ 0) (hy : y ≠ 0) :
    towerOrd v (x * y) = towerOrd v x + towerOrd v y := by
  have hu : Units.mk0 (x * y) (mul_ne_zero hx hy) = Units.mk0 x hx * Units.mk0 y hy := by
    apply Units.ext
    rfl
  unfold towerOrd
  rw [dif_neg (mul_ne_zero hx hy), dif_neg hx, dif_neg hy, hu, map_mul] <;> rfl
end Q473Plus.Cad
