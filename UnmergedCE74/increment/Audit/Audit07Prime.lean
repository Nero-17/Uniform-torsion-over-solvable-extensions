import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Data.Nat.Prime.Basic

namespace Q473Plus.Effect.RankTables

theorem audit07_prime_in_kernel {G H : Type*} [Group G] [Group H]
    (f : G →* H) {x : G} (hx : x ∈ f.ker) (hne : x ≠ 1)
    (hfin : IsOfFinOrder x) :
    ∃ (p : ℕ) (y : G), p.Prime ∧ y ∈ f.ker ∧ y ≠ 1 ∧ y ^ p = 1 := by
  have ho : orderOf x ≠ 1 := fun h => hne (orderOf_eq_one_iff.mp h)
  obtain ⟨p, hp, hd⟩ := Nat.exists_prime_and_dvd ho
  obtain ⟨k, hk⟩ := hd
  have hpos : 0 < orderOf x := hfin.orderOf_pos
  have hkpos : 0 < k := Nat.pos_of_ne_zero (by
    intro hz
    rw [hk, hz, mul_zero] at hpos
    exact (lt_irrefl 0) hpos)
  refine ⟨p, x ^ k, hp, f.ker.pow_mem hx k, ?_, ?_⟩
  · intro h
    have hle := Nat.le_of_dvd hkpos (orderOf_dvd_of_pow_eq_one h)
    have hlt : k < orderOf x := by
      rw [hk]
      simpa only [one_mul] using Nat.mul_lt_mul_of_pos_right hp.one_lt hkpos
    exact (not_lt_of_ge hle) hlt
  · rw [← pow_mul, mul_comm k p, ← hk, pow_orderOf_eq_one]

theorem audit07_kernel_tf_of_prime {G H : Type*} [Group G] [Group H]
    (f : G →* H)
    (kill : ∀ p : ℕ, p.Prime → ∀ y : G, y ∈ f.ker → y ^ p = 1 → y = 1) :
    ∀ x : G, x ∈ f.ker → IsOfFinOrder x → x = 1 := by
  intro x hx hfin
  by_contra hne
  obtain ⟨p, y, hp, hy, hny, hpow⟩ := audit07_prime_in_kernel f hx hne hfin
  exact hny (kill p hp y hy hpow)

#print axioms audit07_kernel_tf_of_prime
end Q473Plus.Effect.RankTables
