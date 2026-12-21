import ChartUnits

namespace Cartier473

theorem frame25 {R : Type*} [CommRing R] {a b : R} (u v w z : Rˣ) (N : ℕ)
    (reg : Function.Injective (fun t : R => a * t))
    (old : b = a * (u : R))
    (newEq : b * (w : R) = (a * (v : R)) * (z : R)) :
    z = v⁻¹ * u * w ∧ z ^ (2*N) = (v⁻¹) ^ (2*N) * u ^ (2*N) * w ^ (2*N) := by
  have eq : u * w = v * z := by
    apply Units.ext
    apply reg
    change a * ((u : R) * (w : R)) = a * ((v : R) * (z : R))
    rw [← mul_assoc, ← mul_assoc, ← old, newEq]
  have hz : z = v⁻¹ * u * w := by
    rw [mul_assoc, eq, inv_mul_cancel_left]
  exact ⟨hz, by rw [hz, mul_pow, mul_pow]⟩

end Cartier473
