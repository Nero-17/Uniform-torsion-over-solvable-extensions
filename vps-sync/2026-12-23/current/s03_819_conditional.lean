import Mathlib

namespace Q473.S819

theorem coeff_units {R K : Type*} [CommRing R] [Field K]
    (red : R →+* K) (liftUnit : ∀ x, red x ≠ 0 → IsUnit x)
    (σ : K ≃+* K) (u t : K) (a b : R) (h : ℕ)
    (hu : u ≠ 0) (hd : 1 < orderOf u) (ho : Odd (orderOf u))
    (hs : σ u = u⁻¹) (ht : σ t = -t)
    (ha : σ (red a) = red a) (hb : σ (red b) = red b)
    (he : u ^ (2^h : ℕ) = red a + red b * t) :
    IsUnit a ∧ IsUnit b := by
  have descend (x : K) (hx : x ^ orderOf u = 1) (sq : x ^ 2 = 1) : x = 1 := by
    obtain ⟨k, hk⟩ := ho
    rw [hk, pow_add, pow_mul, sq, one_pow, one_mul, pow_one] at hx
    exact hx
  have nontriv (m : ℕ) : u ^ (2^m : ℕ) ≠ 1 := by
    induction m with
    | zero =>
      simp only [pow_zero, pow_one]
      intro e
      rw [e, orderOf_one] at hd
      exact (lt_irrefl _ hd)
    | succ m ih =>
      rw [pow_succ, pow_mul]
      intro e
      apply ih
      apply descend _ _ e
      rw [← pow_mul, Nat.mul_comm, pow_mul, pow_orderOf_eq_one, one_pow]
  let x := u ^ (2^h : ℕ)
  have hx : x ≠ 0 := pow_ne_zero _ hu
  have conj : x⁻¹ = red a - red b * t := by
    have eq := congrArg σ he
    rw [map_pow, hs, inv_pow, map_add, map_mul, ha, hb, ht, mul_neg,
      ← sub_eq_add_neg] at eq
    exact eq
  have both : ¬ (red a = 0 ∨ red b = 0) := by
    intro bad
    have sq : (x⁻¹)^2 = x^2 := by
      rw [conj, show x = red a + red b * t from he]
      rcases bad with e | e <;> simp [e]
    have four : x^4 = 1 := by
      calc
        x^4 = (x⁻¹)^2 * x^2 := by rw [sq]; ring
        _ = 1 := by rw [← mul_pow, inv_mul_cancel₀ hx, one_pow]
    apply nontriv (h + 2)
    rw [pow_add, pow_mul]
    exact four
  exact ⟨liftUnit a (fun e => both (.inl e)), liftUnit b (fun e => both (.inr e))⟩

end Q473.S819
