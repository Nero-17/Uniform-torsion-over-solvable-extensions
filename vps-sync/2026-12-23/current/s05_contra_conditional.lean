import Mathlib

namespace Q473.CE74.Contra1440

/-- Relative covolumes use the same reference lattice. The two index
identities include the rank contribution of the homotheties. -/
theorem impossible {p q a b i V W : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hne : p ≠ q)
    (ha : 4*i+2 ≤ a) (hb : 4*i+2 ≤ b)
    (left : p^(4*i) * V = p^a) (right : q^(4*i) * W = q^b)
    (isometry : V = W) : False := by
  have remove_scale (r n X : ℕ) (hr : r.Prime) (hn : 4*i+2 ≤ n)
      (h : r^(4*i) * X = r^n) : X = r^(n-4*i) := by
    apply Nat.eq_of_mul_eq_mul_left (pow_pos hr.pos (4*i))
    rw [h, ← pow_add, Nat.add_sub_of_le (show 4*i ≤ n by omega)]
  rw [remove_scale p a V hp ha left, remove_scale q b W hq hb right] at isometry
  have div : p ∣ q^(b-4*i) := by
    rw [← isometry]
    exact dvd_pow_self p (by omega)
  exact hne ((Nat.prime_dvd_prime_iff_eq hp hq).mp (hp.dvd_of_dvd_pow div))

end Q473.CE74.Contra1440
#print axioms Q473.CE74.Contra1440.impossible
