import Mathlib

namespace Q473.CE74

theorem local_sync_53 {ι : Type*} (S : Finset ι) (e : ι → ℕ → ℚ) (s : ι → ℚ)
    (outside : ∀ i, i ∉ S → (∀ h, e i h = 0) ∧ s i = 0)
    (loc : ∀ i ∈ S, ∃ q H : ℕ, 0 < q ∧ ∀ h ≥ H,
      e i (h + q) - e i h = ((2 : ℚ)^q - 1) * s i * 2^h) :
    ∃ Q H : ℕ, 0 < Q ∧ ∀ h ≥ H, ∀ i,
      e i (h + Q) - e i h = ((2 : ℚ)^Q - 1) * s i * 2^h := by
  classical
  choose q t pos step using fun i : ↥S => loc i.val i.property
  let Q := ∏ i : ↥S, q i
  let H := Finset.univ.sup t
  have hQ : 0 < Q := Finset.prod_pos (fun i _ => pos i)
  refine ⟨Q, H, hQ, ?_⟩
  intro h hh i
  by_cases hi : i ∈ S
  · let j : ↥S := ⟨i, hi⟩
    have ht : t j ≤ h := le_trans (Finset.le_sup (f := t) (Finset.mem_univ j)) hh
    have iter (k : ℕ) :
        e i (h + q j * k) - e i h = ((2 : ℚ)^(q j * k) - 1) * s i * 2^h := by
      induction k with
      | zero => simp
      | succ k ih =>
        have hs : e i (h + q j * k + q j) - e i (h + q j * k) =
            ((2 : ℚ)^(q j) - 1) * s i * 2^(h + q j * k) :=
          step j _ (ht.trans (Nat.le_add_right _ _))
        rw [Nat.mul_succ, ← Nat.add_assoc, pow_add]
        rw [pow_add] at hs
        linear_combination hs + ih
    have hd : q j ∣ Q := Finset.dvd_prod_of_mem q (Finset.mem_univ j)
    obtain ⟨k, hk⟩ := hd
    rw [hk]
    exact iter k
  · obtain ⟨he, hs⟩ := outside i hi
    simp [he, hs]

end Q473.CE74

#print axioms Q473.CE74.local_sync_53
