import ChartUnits

namespace Cartier473

variable {R : Type*} [CommRing R]

private theorem regular_power_mul (a : R)
    (ha : Function.Injective (fun t : R => a * t)) (n : ℕ) :
    Function.Injective (fun t : R => a ^ n * t) := by
  induction n with
  | zero => simpa using (Function.injective_id : Function.Injective (id : R → R))
  | succ n ih =>
    intro x y h
    apply ih
    apply ha
    simpa only [pow_succ', mul_assoc] using h

/-- Compare a regular local equation of the divisor with the specified
hyperplane equation, keeping that equation fixed on both charts. -/
theorem familyUnit (I : Ideal R) (a h : R) (N : ℕ)
    (gen : I = Ideal.span {a})
    (ha : Function.Injective (fun t : R => a * t))
    (power : I ^ (2 * N) = Ideal.span {h}) :
    ∃! u : Rˣ, h = a ^ (2 * N) * (u : R) := by
  apply chartUnitUnique (regular_power_mul a ha (2 * N))
  rw [← power, gen, Ideal.span_singleton_pow]

theorem familyUnit_change (a b h : R) (N : ℕ) (u v w : Rˣ)
    (ha : Function.Injective (fun t : R => a * t))
    (changeGen : b = a * (w : R))
    (first : h = a ^ (2 * N) * (u : R))
    (second : h = b ^ (2 * N) * (v : R)) :
    u = w ^ (2 * N) * v := by
  have transition : b ^ (2 * N) =
      a ^ (2 * N) * ((w ^ (2 * N) : Rˣ) : R) := by
    simp [changeGen, mul_pow]
  exact chartUnitCocycle (regular_power_mul a ha (2 * N)) transition second first

end Cartier473
