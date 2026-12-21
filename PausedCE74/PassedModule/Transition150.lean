import Mathlib
namespace Cartier473
variable {R S : Type*} [CommRing R] [CommRing S]

theorem transitionUnique150 {a c : R} {w z : Rˣ}
    (hc : Function.Injective (fun t : R => c * t))
    (hw : a = (w : R) * c) (hz : a = (z : R) * c) : w = z := by
  apply Units.ext
  apply hc
  change c * (w : R) = c * (z : R)
  rw [mul_comm c (w : R), mul_comm c (z : R)]
  exact hw.symm.trans hz

theorem transitionCocycle150 {a b c : R} {u v w : Rˣ}
    (hc : Function.Injective (fun t : R => c * t))
    (hab : a = (u : R) * b) (hbc : b = (v : R) * c)
    (hac : a = (w : R) * c) : w = u * v := by
  apply transitionUnique150 hc hac
  change a = ((u : R) * (v : R)) * c
  rw [mul_assoc, ← hbc, ← hab]

theorem transitionRestrict150 (f : R →+* S) (a b : R) (u : Rˣ) (v : Sˣ)
    (hu : a = (u : R) * b) (hv : f a = (v : S) * f b)
    (reg : Function.Injective (fun x : S => f b * x)) :
    v = Units.map f.toMonoidHom u := by
  apply transitionUnique150 reg hv
  change f a = f (u : R) * f b
  rw [hu, map_mul]

theorem tripleCertificate150 (u : Rˣ) {a x y w r s p q : R}
    (h₁ : x - r * y = a * p) (h₂ : y - s * w = (↑u * a) * q) :
    x - r * s * w = a * (p + r * ↑u * q) := by
  calc
    x - r * s * w = (x - r * y) + r * (y - s * w) := by ring
    _ = a * p + r * ((↑u * a) * q) := by rw [h₁, h₂]
    _ = a * (p + r * ↑u * q) := by ring
end Cartier473
