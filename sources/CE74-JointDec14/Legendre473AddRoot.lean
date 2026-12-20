import Mathlib

namespace Q473.Legendre473

theorem secant_root_coordinates {R : Type*} [CommRing R] {r s t x y e : R}
    (hsum : r + s + t = 4) (hpair : r * s + r * t + s * t = 3)
    (hprod : r * s * t = 0) (hcurve : y ^ 2 = x * (x - 1) * (x - 3))
    (he : (x - r) * e = 1) :
    let m := y * e
    let X := m ^ 2 + 4 - x - r
    let Y := m * (x - X) - y
    X = r + (r - s) * (r - t) * e ∧
      Y = -(r - s) * (r - t) * y * e ^ 2 := by
  have hfactor : y ^ 2 = (x - r) * (x - s) * (x - t) := by
    linear_combination hcurve + x ^ 2 * hsum - x * hpair + hprod
  have hslope : (y * e) ^ 2 = (x - s) * (x - t) * e := by
    linear_combination e ^ 2 * hfactor + (x - s) * (x - t) * e * he
  have hX : (y * e) ^ 2 + 4 - x - r = r + (r - s) * (r - t) * e := by
    linear_combination hslope + (x + r - s - t) * he - hsum
  dsimp only
  refine ⟨hX, ?_⟩
  rw [hX]
  linear_combination y * he

end Q473.Legendre473
