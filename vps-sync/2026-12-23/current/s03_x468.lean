import Mathlib

namespace Q473.Period468

theorem reduced (q b : ℕ) (hq : 0 < q) (hb : 0 < b) (hlt : b < 2^q - 1) :
    ∃ u n : ℕ, 0 < u ∧ u < n ∧ Odd n ∧ 3 ≤ n ∧
      b * n = u * (2^q - 1) ∧ Nat.Coprime u n ∧
      ∀ h : ℕ, Nat.gcd (u * 2^h) n = 1 ∧
        0 < (u * 2^h) % n ∧ (u * 2^h) % n < n ∧
        Nat.gcd ((u * 2^h) % n) n = 1 := by
  let d := 2^q - 1
  let g := Nat.gcd b d
  let u := b / g
  let n := d / g
  have hg : 0 < g := Nat.gcd_pos_of_pos_left d hb
  have hu : u * g = b := Nat.div_mul_cancel (Nat.gcd_dvd_left b d)
  have hn : n * g = d := Nat.div_mul_cancel (Nat.gcd_dvd_right b d)
  have hp : 0 < u := Nat.pos_of_ne_zero (by
    intro e
    rw [e, zero_mul] at hu
    omega)
  have hl : u < n := by
    apply (mul_lt_mul_iff_left₀ hg).mp
    rw [hu, hn]
    exact hlt
  have hd : d % 2 = 1 := by
    obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hq.ne'
    unfold d
    rw [hk, pow_succ]
    have hk' : 0 < (2:ℕ)^k := by positivity
    omega
  have ho : n % 2 = 1 := by
    rw [← hn, Nat.mul_mod] at hd
    by_contra e
    have ez : n % 2 = 0 := by omega
    simp [ez] at hd
  have hc : Nat.Coprime u n := Nat.coprime_div_gcd_div_gcd hg
  have ht : Nat.Coprime 2 n := by
    change Nat.gcd 2 n = 1
    rw [Nat.gcd_rec 2 n, ho]
    decide
  refine ⟨u, n, hp, hl, ⟨n / 2, by omega⟩, by omega, ?_, hc, ?_⟩
  · change b * n = u * d
    calc
      b * n = (u * g) * n := congrArg (· * n) hu.symm
      _ = u * (n * g) := by ring
      _ = u * d := by rw [hn]
  · intro h
    have hm : Nat.gcd (u * 2^h) n = 1 := hc.mul_left (ht.pow_left h)
    have hr : Nat.gcd ((u * 2^h) % n) n = 1 := by
      rw [← Nat.gcd_rec n, Nat.gcd_comm]
      exact hm
    refine ⟨hm, ?_, Nat.mod_lt _ (by omega), hr⟩
    by_contra! he
    have hz : (u * 2^h) % n = 0 := by omega
    rw [hz, Nat.gcd_zero_left] at hr
    omega

-- Long division reads the most significant bit before doubling the remainder.
theorem leadingBit {r n : ℕ} (hr : r < n) :
    (2*r) / n = if n ≤ 2*r then 1 else 0 := by
  split
  · have h1 := (Nat.le_div_iff_mul_le (show 0 < n by omega)).2
      (show 1*n ≤ 2*r by omega)
    have h2 := (Nat.div_lt_iff_lt_mul (show 0 < n by omega)).2
      (show 2*r < 2*n by omega)
    omega
  · exact Nat.div_eq_of_lt (by omega)

end Q473.Period468
