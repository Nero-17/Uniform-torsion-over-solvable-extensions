import Mathlib

namespace Q473.CE74

variable {R I : Type*} [CommRing R] [IsDomain R]

private theorem leastEntry (total : ∀ a b : R, a ∣ b ∨ b ∣ a)
    (x : I → R) (s : Finset I) (j : I) :
    ∃ i, x i ∣ x j ∧ ∀ k ∈ s, x i ∣ x k := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨j, dvd_refl _, by simp⟩
  | @insert a s _ ih =>
    obtain ⟨i, hij, hi⟩ := ih
    rcases total (x i) (x a) with h | h
    · exact ⟨i, hij, by simpa only [Finset.forall_mem_insert] using And.intro h hi⟩
    · refine ⟨a, dvd_trans h hij, ?_⟩
      rw [Finset.forall_mem_insert]
      exact ⟨dvd_refl _, fun k hk => dvd_trans h (hi k hk)⟩

/-- Index entries by pairs of basis indices. The second input y is δ times
the approximating matrix, so both inputs have integral entries. -/
theorem normalizeApproximation [Fintype I] (total : ∀ a b : R, a ∣ b ∨ b ∣ a)
    (δ π : R) (hd : δ ≠ 0) (x y : I → R) (small : ∃ j, x j ∣ δ)
    (err : ∀ k, δ ^ 2 * π ∣ δ * x k - y k) :
    ∃ (i : I) (u v : I → R), x i ≠ 0 ∧ x i ∣ δ ∧ u i = 1 ∧
      (∀ k, x k = x i * u k) ∧ (∀ k, y k = δ * x i * v k) ∧
      ∀ k, π ∣ u k - v k := by
  obtain ⟨j, hj⟩ := small
  obtain ⟨i, hij, hi⟩ := leastEntry total x Finset.univ j
  have h := dvd_trans hij hj
  obtain ⟨d, he⟩ := h
  have hn : x i ≠ 0 := fun hz => hd (by simpa [hz] using he)
  choose u hu using (fun k => show ∃ a, x k = x i * a from hi k (Finset.mem_univ k))
  choose e he' using (fun k => show ∃ a, δ * x k - y k = δ ^ 2 * π * a from err k)
  refine ⟨i, u, fun k => u k - d * π * e k, hn, ⟨d, he⟩, ?_, hu, ?_, ?_⟩
  · apply mul_left_cancel₀ hn
    rw [mul_one]
    exact (hu i).symm
  · intro k
    calc
      y k = δ * x k - δ ^ 2 * π * e k := by rw [← he']; ring
      _ = _ := by rw [hu k, he]; ring
  · intro k
    exact ⟨d * e k, by ring⟩

end Q473.CE74
