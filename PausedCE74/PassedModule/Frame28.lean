import Frame25

namespace Cartier473

theorem frame28 {R : Type*} [CommRing R] {a b : R} (u v w z : Rˣ) (N : ℕ)
    (reg : Function.Injective (fun t : R => a * t))
    (old : b = a * (u : R))
    (newEq : b * (w : R) = (a * (v : R)) * (z : R)) :
    (z⁻¹) ^ (2*N) = (w⁻¹) ^ (2*N) * (u⁻¹) ^ (2*N) * v ^ (2*N) := by
  have hz := (frame25 u v w z N reg old newEq).1
  rw [hz, mul_inv_rev, mul_inv_rev, inv_inv, mul_pow, mul_pow, mul_assoc]

end Cartier473
