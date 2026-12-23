import Mathlib

namespace Q473.CE74

theorem positive_ray_cycle_2532 (e : ℕ) (he : 0 < e) (a : ℂ) (ha : a ≠ 0) :
    let ζ := Complex.exp (2 * Real.pi * Complex.I / (e : ℂ))
    let label := fun k : ℕ => a * ζ ^ k
    (∀ k, label k ^ e = a ^ e) ∧
    (∀ k, label k * ζ = label (k+1)) ∧
    (∀ k, label k = a ↔ e ∣ k) ∧
    (∀ b : ℂ, b ^ e = a ^ e → ∃ i < e, ∀ k : ℕ, b * ζ ^ k = label (i+k)) := by
  intro ζ label
  have hz : IsPrimitiveRoot ζ e := Complex.isPrimitiveRoot_exp e he.ne'
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro k
    change (a * ζ ^ k) ^ e = _
    rw [mul_pow, pow_right_comm, hz.pow_eq_one, one_pow, mul_one]
  · intro k
    change a * ζ ^ k * ζ = a * ζ ^ (k+1)
    rw [pow_succ, mul_assoc]
  · intro k
    change a * ζ ^ k = a ↔ _
    rw [mul_eq_left₀ ha]
    exact hz.pow_eq_one_iff_dvd k
  · intro b hb
    have h : (b / a) ^ e = 1 := by
      rw [div_pow, hb, div_self (pow_ne_zero e ha)]
    letI : NeZero e := ⟨he.ne'⟩
    obtain ⟨i, hi, hpow⟩ := hz.eq_pow_of_pow_eq_one h
    refine ⟨i, hi, ?_⟩
    intro k
    change b * ζ ^ k = a * ζ ^ (i+k)
    rw [pow_add, ← mul_assoc]
    have hba : b = ζ ^ i * a := (div_eq_iff ha).mp (by first | exact hpow | exact hpow.symm)
    rw [hba, mul_comm (ζ ^ i) a]

end Q473.CE74
#print axioms Q473.CE74.positive_ray_cycle_2532
