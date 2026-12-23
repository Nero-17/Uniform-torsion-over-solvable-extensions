import Mathlib

namespace Q473.CE74.Phase426

open scoped Classical in
theorem group_phase {ι : Type*} (S : Finset ι) (a c : ι → ℚ)
    (e : ι → ℕ → ℤ) (H : Set ℕ) (p : ℕ) (hp : p.Prime)
    (fixed : ∀ i ∈ S, ∀ j ∈ S, a i = a j →
      ∃ d : ℤ, ∀ h ∈ H, e i h - e j h = d) :
    ∃ (r : ℚ → ℕ → ℤ) (C : ℚ → ℚ),
      (∀ q ∈ S.image a, ∃ j ∈ S, a j = q ∧ r q = e j) ∧
      ∀ h ∈ H, (∑ i ∈ S, c i * (p : ℚ) ^ e i h) =
        ∑ q ∈ (S.image a).filter (fun q => C q ≠ 0), C q * (p : ℚ) ^ r q h := by
  classical
  have reps (q : ℚ) : ∃ f : ℕ → ℤ, q ∈ S.image a →
      ∃ j ∈ S, a j = q ∧ f = e j := by
    by_cases h : q ∈ S.image a
    · obtain ⟨j, hj, he⟩ := Finset.mem_image.mp h
      exact ⟨e j, fun _ => ⟨j, hj, he, rfl⟩⟩
    · exact ⟨0, fun h' => (h h').elim⟩
  choose r hr using reps
  have offsets (i : ι) : ∃ d : ℤ, i ∈ S → ∀ h ∈ H, e i h - r (a i) h = d := by
    by_cases hi : i ∈ S
    · obtain ⟨j, hj, ha, he⟩ := hr (a i) (Finset.mem_image_of_mem a hi)
      obtain ⟨d, hd⟩ := fixed i hi j hj ha.symm
      exact ⟨d, fun _ => by rw [he]; exact hd⟩
    · exact ⟨0, fun h => (hi h).elim⟩
  choose d hd using offsets
  let C := fun q => ∑ i ∈ S, if a i = q then c i * (p : ℚ) ^ d i else 0
  refine ⟨r, C, hr, ?_⟩
  intro h hh
  have hn : (p : ℚ) ≠ 0 := by exact_mod_cast hp.ne_zero
  rw [Finset.sum_filter]
  calc
    _ = ∑ i ∈ S, ∑ q ∈ S.image a,
          (if a i = q then c i * (p : ℚ) ^ d i else 0) * (p : ℚ) ^ r q h := by
      apply Finset.sum_congr rfl
      intro i hi
      rw [Finset.sum_eq_single_of_mem (a i) (Finset.mem_image_of_mem a hi)]
      · rw [if_pos rfl, mul_assoc, ← zpow_add₀ hn, ← hd i hi h hh, sub_add_cancel]
      · intro q _ hq
        rw [if_neg (Ne.symm hq), zero_mul]
    _ = _ := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro q _
      rw [← Finset.sum_mul]
      change C q * _ = _
      by_cases hq : C q = 0 <;> simp [hq]

end Q473.CE74.Phase426
#print axioms Q473.CE74.Phase426.group_phase
