import Mathlib

namespace Q473.CE74.PrimeSearch

def good (p : ℕ) := p.Prime ∧ p % 4 = 1

theorem fresh (s : Finset ℕ) {p : ℕ} (hp : p.Prime)
    (hd : p ∣ (2 * ∏ q ∈ s, q) ^ 2 + 1) : good p ∧ p ∉ s := by
  let a := 2 * ∏ q ∈ s, q
  change p ∣ a ^ 2 + 1 at hd
  have hn : ¬ p ∣ a := by
    intro h
    have h2 : p ∣ a ^ 2 := by rw [sq]; exact dvd_mul_of_dvd_left h _
    apply hp.not_dvd_one
    simpa using Nat.dvd_sub hd h2
  have hne : p ≠ 2 := by
    intro he
    apply hn
    rw [he]
    exact dvd_mul_right 2 _
  have ho := hp.mod_two_eq_one_iff_ne_two.mpr hne
  haveI : Fact p.Prime := ⟨hp⟩
  have hz : ((a : ZMod p) ^ 2) = -1 := by
    apply eq_neg_iff_add_eq_zero.mpr
    simpa using (ZMod.natCast_eq_zero_iff (a ^ 2 + 1) p).mpr hd
  have h3 := ZMod.mod_four_ne_three_of_sq_eq_neg_one hz
  refine ⟨⟨hp, by omega⟩, fun h => hn (dvd_mul_of_dvd_right ?_ 2)⟩
  exact Finset.dvd_prod_of_mem (fun q => q) h

theorem ascending (C : ℕ) : good (Nat.nth good C) ∧ StrictMono (Nat.nth good) := by
  classical
  have hi : (Set.ofPred good).Infinite := by
    intro hf
    let s := hf.toFinset
    have hpos : 0 < ∏ q ∈ s, q := by
      apply Finset.prod_pos
      intro q hq
      have hg : good q := hf.mem_toFinset.mp hq
      exact hg.1.pos
    have ha : 0 < (2 * ∏ q ∈ s, q) ^ 2 := by positivity
    obtain ⟨p, hp, hd⟩ := Nat.exists_prime_and_dvd
      (show (2 * ∏ q ∈ s, q) ^ 2 + 1 ≠ 1 by omega)
    obtain ⟨hg, hn⟩ := fresh s hp hd
    exact hn (hf.mem_toFinset.mpr hg)
  exact ⟨Nat.nth_mem_of_infinite hi C, Nat.nth_strictMono hi⟩

end Q473.CE74.PrimeSearch
