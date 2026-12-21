import Mathlib

namespace Q473Plus.Volume

variable {R : Type*} [CommRing R]

/-- Cancellation also holds in a chart with zero divisors, provided the
chosen boundary equation acts injectively. -/
theorem root_regular_power_cancel (t : R)
    (reg : ∀ b : R, t * b = 0 → b = 0) (i j : ℕ) (b : R) :
    t ^ i * b ∈ (Ideal.span ({t} : Set R)) ^ (i + j) ↔
      b ∈ (Ideal.span ({t} : Set R)) ^ j := by
  have inj : ∀ m : ℕ, Function.Injective (fun c : R => t ^ m * c) := by
    intro m
    induction m with
    | zero =>
      intro a b h
      simpa using h
    | succ m ih =>
      intro c d h
      change t ^ (m + 1) * c = t ^ (m + 1) * d at h
      rw [pow_succ, mul_assoc, mul_assoc] at h
      have he : t * c = t * d := ih h
      exact sub_eq_zero.mp (reg (c - d) (by rw [mul_sub, he, sub_self]))
  rw [Ideal.span_singleton_pow, Ideal.span_singleton_pow,
    Ideal.mem_span_singleton, Ideal.mem_span_singleton, pow_add]
  constructor
  · rintro ⟨c, hc⟩
    rw [mul_assoc] at hc
    exact ⟨c, inj i hc⟩
  · rintro ⟨c, hc⟩
    exact ⟨c, by rw [hc, mul_assoc]⟩

/-- A coordinate power pulled back through an injective root chart is regular. -/
theorem root_coordinate_regular {σ k : Type*} [Field k]
    (φ : R →+* MvPolynomial σ k) (hinj : Function.Injective φ)
    (a : R) (v : σ) (e : ℕ) (u : MvPolynomial σ k) (hu : IsUnit u)
    (ha : φ a = MvPolynomial.X v ^ e * u) :
    (∀ b : R, a * b = 0 → b = 0) ∧
    ∀ (i j : ℕ) (b : R), a ^ i * b ∈ (Ideal.span ({a} : Set R)) ^ (i + j) ↔
      b ∈ (Ideal.span ({a} : Set R)) ^ j := by
  have reg : ∀ b : R, a * b = 0 → b = 0 := by
    intro b hb
    have h := congrArg φ hb
    rw [map_mul, map_zero, ha] at h
    have hn : (MvPolynomial.X v : MvPolynomial σ k) ^ e * u ≠ 0 :=
      mul_ne_zero (pow_ne_zero e (MvPolynomial.X_ne_zero v)) hu.ne_zero
    apply hinj
    rw [map_zero]
    exact (mul_eq_zero.mp h).resolve_left hn
  exact ⟨reg, root_regular_power_cancel a reg⟩

end Q473Plus.Volume
