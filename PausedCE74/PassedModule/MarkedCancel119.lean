import KummerMarkedRestriction2548
import Q473RootRegularCancel
open Q473Plus.Volume
namespace Q473.Kummer473
theorem markedCancel119 {R A : Type} [CommRing R] [CommRing A]
    (q : R →+* A) (f E : R)
    (he : E * (1 - E) ∈ Ideal.span ({f} : Set R)) (hu : IsUnit (q E))
    (t : A) (e : ℕ) (hx : q f = t ^ e)
    (reg : ∀ b : A, t * b = 0 → b = 0) (i j : ℕ) (b : A) :
    let J := Ideal.span {f} ⊔ Ideal.span {1 - E}
    (q f) ^ i * b ∈ Ideal.map q (J ^ (i + j)) ↔ b ∈ Ideal.map q (J ^ j) := by
  dsimp only
  rw [markedKummerPowers2548 q f E he hu t e hx (i + j),
    markedKummerPowers2548 q f E he hu t e hx j, hx, ← pow_mul, Nat.mul_add]
  exact root_regular_power_cancel t reg (e * i) (e * j) b
end Q473.Kummer473
