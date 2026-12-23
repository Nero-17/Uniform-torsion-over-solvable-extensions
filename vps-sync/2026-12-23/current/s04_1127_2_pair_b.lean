import Mathlib

namespace Q473.CE74.AdditionGraph1127B

variable {R : Type*} [CommRing R]

/-- Symmetric polarization matrices, stored as (11,12,22). -/
def pull (q x y : R) : R × R × R :=
  (q * x * x, q * x * y, q * y * y)

def determinant (m : R × R × R) : R :=
  m.1 * m.2.2 - m.2.1 ^ 2

theorem threeFactors (q : R) :
    determinant (pull q 1 0 + pull q 0 1 + pull q 1 1) = 3 * q ^ 2 := by
  simp [determinant, pull]
  <;> ring

/-- Pullback along (x,y) ↦ (x,y,x+y), in additive Picard notation.
The coefficient ring may itself be a polynomial ring. -/
theorem graphHilbert {L : Type*} [AddCommMonoid L]
    (a : ℕ) (N t : R) (factor : R → R → R → L)
    (pol : L →+ R × R × R) (chi : L → R)
    (pullback : ∀ q x y, pol (factor q x y) = pull q x y)
    (rr : ∀ D, chi D = determinant (pol D) ^ a) :
    chi (factor (2*N*t) 1 0 + factor (2*N*t) 0 1 + factor (2*N*t) 1 1) =
      3 ^ a * (2*N*t) ^ (2*a) := by
  rw [rr, map_add, map_add, pullback, pullback, pullback, threeFactors,
    mul_pow, pow_mul]

end Q473.CE74.AdditionGraph1127B
