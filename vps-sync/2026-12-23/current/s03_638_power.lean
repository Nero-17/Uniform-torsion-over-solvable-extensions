import Mathlib

namespace Q473Plus.S03

open QuadraticAlgebra

theorem power638 {p : ℕ} [Fact p.Prime] (_hp : 5 ≤ p)
    (D : ℤ_[p]) (_hu : IsUnit D) (hd : ¬ IsSquare D)
    (x : QuadraticAlgebra ℤ_[p] D 0)
    (hx : x * ⟨1, -(p : ℤ_[p])⟩ = ⟨1, (p : ℤ_[p])⟩) :
    ∃ X : (QuadraticAlgebra ℤ_[p] D 0)ˣ, X.val = x ∧
      ∀ j : ℤ, (X ^ j).val =
        if j < 0 then star (x ^ j.natAbs) else x ^ j.natAbs := by
  let v : QuadraticAlgebra ℤ_[p] D 0 := ⟨1, -(p : ℤ_[p])⟩
  have hv : star v = (⟨1, (p : ℤ_[p])⟩ : QuadraticAlgebra ℤ_[p] D 0) := by
    ext <;> simp [v]
  have h : x * v = star v := hx.trans hv.symm
  have h' : star v * star x = v := by
    rw [← star_mul, h, star_star]
  have he : (x * star x) * v = v := by
    rw [mul_right_comm, h, h']
  have hn : (1 : ℤ_[p]) - D * (p : ℤ_[p]) ^ 2 ≠ 0 := by
    intro hz
    apply hd
    refine ⟨D * (p : ℤ_[p]), ?_⟩
    calc
      D = D * 1 := (mul_one D).symm
      _ = D * (D * (p : ℤ_[p]) ^ 2) := congrArg (D * ·) (sub_eq_zero.mp hz)
      _ = _ := by ring
  have cancel : ∀ y : QuadraticAlgebra ℤ_[p] D 0, y * v = v → y = 1 := by
    intro y hy
    have ht := congrArg (fun z : QuadraticAlgebra ℤ_[p] D 0 => z * star v) hy
    have prod : v * star v =
        (⟨1 - D * (p : ℤ_[p]) ^ 2, 0⟩ : QuadraticAlgebra ℤ_[p] D 0) := by
      rw [hv]
      ext <;> simp [v] <;> ring
    rw [mul_assoc, prod] at ht
    have hr := congrArg (fun z : QuadraticAlgebra ℤ_[p] D 0 => z.re) ht
    have hi := congrArg (fun z : QuadraticAlgebra ℤ_[p] D 0 => z.im) ht
    simp only [QuadraticAlgebra.re_mul, QuadraticAlgebra.im_mul, mul_zero, zero_mul,
      add_zero, zero_add] at hr hi
    rw [QuadraticAlgebra.ext_iff]
    constructor
    · change y.re = 1
      apply mul_right_cancel₀ hn
      simpa only [one_mul] using hr
    · change y.im = 0
      apply mul_right_cancel₀ hn
      simpa only [zero_mul] using hi
  have hm := cancel _ he
  let X : (QuadraticAlgebra ℤ_[p] D 0)ˣ :=
    ⟨x, star x, hm, (mul_comm _ _).trans hm⟩
  refine ⟨X, rfl, ?_⟩
  intro j
  cases j with
  | ofNat n =>
    rw [if_neg (not_lt.mpr (Int.natCast_nonneg n) : ¬ (Int.ofNat n) < 0)]
    change (↑(X ^ (n : ℤ)) : QuadraticAlgebra ℤ_[p] D 0) = x ^ n
    rw [zpow_natCast, Units.val_pow_eq_pow_val] <;> rfl
  | negSucc n =>
    rw [if_pos (by omega : Int.negSucc n < 0)]
    change (↑(X ^ (-((n + 1 : ℕ) : ℤ))) : QuadraticAlgebra ℤ_[p] D 0) =
      star (x ^ (n + 1))
    rw [zpow_neg, zpow_natCast, ← inv_pow, Units.val_pow_eq_pow_val, star_pow] <;> rfl

end Q473Plus.S03
