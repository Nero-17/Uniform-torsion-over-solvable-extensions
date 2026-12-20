import Mathlib

namespace Q473.Variety.Legendre473

variable {R S : Type*} [CommRing R] [CommRing S]

theorem secant_on_curve {x y z w m : R}
    (hx : y ^ 2 = x * (x - 1) * (x - 3))
    (hz : w ^ 2 = z * (z - 1) * (z - 3))
    (hm : w - y = m * (z - x)) (hu : IsUnit (z - x)) :
    let X := m ^ 2 + 4 - x - z
    let Y := m * (x - X) - y
    Y ^ 2 = X * (X - 1) * (X - 3) := by
  rw [show w = m * (z - x) + y from sub_eq_iff_eq_add.mp hm] at hz
  have h : x ^ 2 + x * z + z ^ 2 - 4 * (x + z) + 3 -
      2 * m * y - m ^ 2 * (z - x) = 0 := by
    apply hu.mul_right_cancel
    linear_combination hx - hz
  dsimp only
  linear_combination hx - (m ^ 2 + 4 - x - z - x) * h

theorem map_secant (f : R →+* S) (x y z m : R) :
    let X := m ^ 2 + 4 - x - z
    let X' := f m ^ 2 + 4 - f x - f z
    f X = X' ∧ f (m * (x - X) - y) = f m * (f x - X') - f y := by
  simp [map_ofNat]

end Q473.Variety.Legendre473
