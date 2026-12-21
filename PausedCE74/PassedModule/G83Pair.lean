import Mathlib
namespace Audit.G82
theorem cancel_square_on_mu {G : Type*} [CommGroup G] {p u : ℕ}
    (hp : p.Prime) (hne : p ≠ 3) {x y : G}
    (hx : x ^ (3 ^ u : ℕ) = 1) (hy : y ^ (3 ^ u : ℕ) = 1)
    (h : x ^ (p ^ 2) = y ^ (p ^ 2)) : x = y := by
  have cop : Nat.Coprime p 3 := (Nat.coprime_primes hp (by decide : Nat.Prime 3)).2 hne
  have cop' : Nat.Coprime (p ^ 2) (3 ^ u) := (cop.pow_left 2).pow_right u
  have h₁ : (x / y) ^ (p ^ 2) = 1 := by rw [div_pow]; exact div_eq_one.mpr h
  have h₂ : (x / y) ^ (3 ^ u : ℕ) = 1 := by rw [div_pow]; exact div_eq_one.mpr (hx.trans hy.symm)
  have hd := Nat.dvd_gcd (orderOf_dvd_of_pow_eq_one h₁) (orderOf_dvd_of_pow_eq_one h₂)
  rw [cop'.gcd_eq_one] at hd
  have ho := pow_orderOf_eq_one (x / y)
  rw [Nat.eq_one_of_dvd_one hd, pow_one] at ho
  exact div_eq_one.mp ho
end Audit.G82

