import Mathlib

namespace Q473Plus.Effect.Degree
open Polynomial

variable {K R : Type} [Field K] [CommRing R] [Algebra K R] {e : ℕ}

private theorem algebra_roots_zero (r : Fin e → K) (hr : Function.Injective r)
    (p : Polynomial R) (hp : p.degree < e)
    (h : ∀ i, p.eval (algebraMap K R (r i)) = 0) : p = 0 := by
  nontriviality R
  induction e generalizing p with
  | zero =>
    by_contra hn
    rw [degree_eq_natDegree hn, Nat.cast_zero] at hp
    exact (not_lt_of_ge (show (0 : WithBot ℕ) ≤ (p.natDegree : WithBot ℕ) by
      exact WithBot.coe_le_coe.mpr (Nat.zero_le _))) hp
  | succ e ih =>
    obtain ⟨q, rfl⟩ := (dvd_iff_isRoot.mpr (show IsRoot p (algebraMap K R (r 0)) from h 0))
    by_cases hn : q = 0
    · rw [hn, mul_zero]
    have hq : q.degree < e := by
      have hl : (X - C (algebraMap K R (r 0))).leadingCoeff * q.leadingCoeff ≠ 0 := by
        rw [leadingCoeff_X_sub_C, one_mul]
        exact leadingCoeff_ne_zero.mpr hn
      rw [degree_mul' hl,
        degree_X_sub_C, degree_eq_natDegree hn, add_comm, Nat.cast_succ] at hp
      rw [degree_eq_natDegree hn]
      have a : q.natDegree + 1 < e + 1 := WithBot.coe_lt_coe.mp hp
      exact WithBot.coe_lt_coe.mpr (Nat.lt_of_succ_lt_succ a)
    have hz (i : Fin e) : q.eval (algebraMap K R (r i.succ)) = 0 := by
      have he := h i.succ
      rw [eval_mul, eval_sub, eval_X, eval_C, ← map_sub] at he
      have hu := (isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr
        (hr.ne (Fin.succ_ne_zero i)))).map (algebraMap K R)
      obtain ⟨u, eu⟩ := hu
      rw [← eu] at he
      have he' := congrArg (fun y : R => (↑(u⁻¹) : R) * y) he
      simpa only [← mul_assoc, Units.inv_mul, one_mul, mul_zero] using he'
    rw [ih (fun i => r i.succ) (hr.comp (Fin.succ_injective _)) q hq hz, mul_zero]

theorem algebra_inj (r : Fin e → K) (hr : Function.Injective r) (p q : Polynomial R)
    (hp : p.degree < e) (hq : q.degree < e)
    (h : ∀ i, p.eval (algebraMap K R (r i)) = q.eval (algebraMap K R (r i))) :
    p = q := by
  apply sub_eq_zero.mp
  apply algebra_roots_zero r hr (p - q) (lt_of_le_of_lt (degree_sub_le p q) (max_lt hp hq))
  intro i
  rw [eval_sub, h i, sub_self]

end Q473Plus.Effect.Degree

