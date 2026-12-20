import Mathlib

namespace Q473Plus.Lie.Grid

/-- The quotient after cancellation is still an integral element,
even if the two original values were nonintegral. -/
theorem minorFraction_precision {R K ι : Type*} [CommRing R] [Field K]
    (φ : R →+* K) (p : R) (hp : φ p ≠ 0)
    (F : Finset ι) (a b : ι → R) (u v : ι → K)
    (N s : ℕ) (hs : 2*s ≤ N)
    (near : ∀ i ∈ F, p^N ∣ a i - b i)
    (left : ∀ i ∈ F, φ (a i) = φ p ^ (2*s) * u i)
    (right : ∀ i ∈ F, φ (b i) = φ p ^ (2*s) * v i) :
    ∀ i ∈ F, ∃ z : R, u i - v i = φ p ^ (N - 2*s) * φ z := by
  intro i hi
  obtain ⟨z,hz⟩ := near i hi
  refine ⟨z, mul_left_cancel₀ (pow_ne_zero (2*s) hp) ?_⟩
  rw [mul_sub, ← left i hi, ← right i hi, ← map_sub, hz, map_mul, map_pow,
    ← mul_assoc (φ p ^ (2*s)) (φ p ^ (N - 2*s)) (φ z), ← pow_add, Nat.add_sub_of_le hs]

end Q473Plus.Lie.Grid

