import TowerGlobalActual

namespace Q473Plus.Cad

theorem tower_clear_divisors {K V I : Type*} [Field K]
    (g : V → K) (ord : I → K → ℤ) (A D : I → ℤ) (m : ℕ)
    (ample : Set K)
    (mul_ord : ∀ i x y, x ≠ 0 → y ≠ 0 →
      ord i (x * y) = ord i x + ord i y)
    (mem_ample : ∀ x, x ∈ ample ↔
      x = 0 ∨ ∀ i, 0 ≤ ord i x + (m : ℤ) * A i)
    (t : K) (ht : t ≠ 0)
    (shift : ∀ i, D i ≤ ord i t + A i)
    (regular : ∀ z, g z ≠ 0 → ∀ i, 0 ≤ ord i (g z) + (m : ℤ) * D i) :
    ∃ c : K, c ≠ 0 ∧ ∀ z, c * g z ∈ ample := by
  have ord_pow (i : I) (n : ℕ) : ord i (t ^ n) = (n : ℤ) * ord i t := by
    induction n with
    | zero =>
      have h := mul_ord i 1 1 one_ne_zero one_ne_zero
      rw [one_mul] at h
      rw [pow_zero, Nat.cast_zero, zero_mul]
      omega
    | succ n ih =>
      rw [pow_succ, mul_ord i _ _ (pow_ne_zero n ht) ht, ih,
        Nat.cast_succ, add_mul, one_mul]
  refine ⟨t ^ m, pow_ne_zero m ht, fun z => (mem_ample _).2 ?_⟩
  by_cases hz : g z = 0
  · exact Or.inl (by rw [hz, mul_zero])
  right
  intro i
  rw [mul_ord i _ _ (pow_ne_zero m ht) hz, ord_pow]
  have h := mul_le_mul_of_nonneg_left (shift i) (Int.natCast_nonneg m)
  rw [mul_add] at h
  have hr := regular z hz i
  omega

end Q473Plus.Cad
