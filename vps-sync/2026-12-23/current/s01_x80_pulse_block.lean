import Mathlib

namespace Q473.CE74.Pulse80

def pulse (q h : ℕ) : ℕ := if q ∣ h then 1 else 0

theorem pulse_block (B : ℕ) (T : ℕ → ℕ) :
    ∃ (q : ℕ) (w : ℕ → ℕ) (u n r : ℕ),
      B < q ∧ 2 ≤ q ∧ w = pulse q ∧
      (∀ h, w h = 0 ∨ w h = 1) ∧ w 0 = 1 ∧ w 1 = 0 ∧
      (∀ h, w (h + q) = w h) ∧
      (∑ h ∈ Finset.range q, w h * 2 ^ (q - 1 - h)) = u ∧
      u = 2 ^ (q - 1) ∧ n = 2 ^ q - 1 ∧
      Nat.Coprime u n ∧ 0 < u ∧ u < n ∧
      max (T n) n ≤ r ∧ Nat.ModEq n r u := by
  let q := B + 2
  let u := 2 ^ (q - 1)
  let n := 2 ^ q - 1
  have hq : 2 ≤ q := by unfold q; omega
  have hu : 1 < u := by
    unfold u
    exact one_lt_pow₀ (by decide : (1 : ℕ) < 2) (by omega)
  have he : 2 * u = n + 1 := by
    have hp : 2 ^ q = u * 2 := by
      unfold u
      rw [← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ q)]
    unfold n
    rw [hp]
    omega
  have hn : 0 < n := by omega
  have hc : Nat.Coprime u n := by
    have h₁ : Nat.gcd u n ∣ n + 1 := by
      rw [← he]
      exact dvd_mul_of_dvd_right (Nat.gcd_dvd_left u n) 2
    have h₂ : Nat.gcd u n ∣ 1 :=
      (Nat.dvd_add_right (Nat.gcd_dvd_right u n)).mp h₁
    exact Nat.eq_one_of_dvd_one h₂
  let t := max (T n) n
  refine ⟨q, pulse q, u, n, u + t * n, by unfold q; omega, hq, rfl,
    ?_, ?_, ?_, ?_, ?_, rfl, rfl, hc, by omega, by omega, ?_, ?_⟩
  · intro h
    unfold pulse
    split <;> simp
  · simp [pulse]
  · have h : ¬ q ∣ 1 := fun hd => by
      have := Nat.le_of_dvd (by decide : 0 < 1) hd
      omega
    simp [pulse, h]
  · intro h
    simp [pulse]
  · rw [Finset.sum_eq_single_of_mem 0 (Finset.mem_range.mpr (by omega : 0 < q))]
    · simp [pulse, u]
    · intro h hh hne
      have hlt := Finset.mem_range.mp hh
      have hd : ¬ q ∣ h := fun d => (Nat.not_le_of_lt hlt)
        (Nat.le_of_dvd (Nat.pos_of_ne_zero hne) d)
      simp [pulse, hd]
  · exact le_trans (Nat.le_mul_of_pos_right t hn) (Nat.le_add_left _ _)
  · exact Nat.add_mul_modulus_modEq_iff.mpr (Nat.ModEq.refl _)

end Q473.CE74.Pulse80
