import Mathlib

namespace Q473Plus

private theorem scaled_image_order {p i a : ℕ} (hp : p.Prime)
    {I : Type} [Fintype I] (order : Fintype.card I = p ^ a)
    (minor : (Fin (2*i+1) → Fin (p^2)) ↪ I) :
    ∃ b : ℕ, 2 ≤ b ∧ Fintype.card I = p ^ (4*i) * p ^ b := by
  have h := Fintype.card_le_of_injective minor minor.injective
  rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, order, ← pow_mul] at h
  have bound : 2 * (2*i+1) ≤ a := by
    by_contra! bad
    exact (Nat.pow_lt_pow_right hp.one_lt bad).not_ge h
  refine ⟨a - 4*i, by omega, ?_⟩
  rw [order, ← pow_add, Nat.add_sub_of_le (show 4*i ≤ a by omega)]

theorem distinct_scaled_image_orders {p q i a c : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hne : p ≠ q)
    {I J : Type} [Fintype I] [Fintype J]
    (op : Fintype.card I = p ^ a) (oq : Fintype.card J = q ^ c)
    (mp : (Fin (2*i+1) → Fin (p^2)) ↪ I)
    (mq : (Fin (2*i+1) → Fin (q^2)) ↪ J) :
    Fintype.card I * q ^ (4*i) ≠ Fintype.card J * p ^ (4*i) := by
  obtain ⟨b, hb, eb⟩ := scaled_image_order hp op mp
  obtain ⟨d, _, ed⟩ := scaled_image_order hq oq mq
  intro eq
  rw [eb, ed] at eq
  have eq' : p ^ b = q ^ d := by
    apply Nat.eq_of_mul_eq_mul_left (show 0 < p ^ (4*i) * q ^ (4*i) from
      Nat.mul_pos (pow_pos hp.pos _) (pow_pos hq.pos _))
    calc
      _ = p ^ (4*i) * p ^ b * q ^ (4*i) := by ac_rfl
      _ = q ^ (4*i) * q ^ d * p ^ (4*i) := eq
      _ = _ := by ac_rfl
  have div : p ∣ q ^ d := eq' ▸ (dvd_pow_self p (show b ≠ 0 by omega))
  exact hne ((Nat.prime_dvd_prime_iff_eq hp hq).mp (hp.dvd_of_dvd_pow div))

end Q473Plus
