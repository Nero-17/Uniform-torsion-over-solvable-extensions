import Mathlib
namespace Q473Plus.Effect.Payload.HilbertSingle
theorem polynomial_eq_of_samples (P Q : Polynomial ℚ) (d : ℕ)
    (hp : P.natDegree ≤ d) (hq : Q.natDegree ≤ d)
    (h : ∀ i : Fin (d + 1),
      P.eval ((i.val : ℚ) + 1) = Q.eval ((i.val : ℚ) + 1)) :
    P = Q := by
  by_contra hne
  have hn : P - Q ≠ 0 := sub_ne_zero.mpr hne
  let f : Fin (d + 1) → ℚ := fun i => (i.val : ℚ) + 1
  have hf : Function.Injective f := by
    intro i j hij
    apply Fin.ext
    have e : (i.val : ℚ) = (j.val : ℚ) := add_right_cancel hij
    exact_mod_cast e
  have hs : Finset.univ.image f ⊆ (P - Q).roots.toFinset := by
    intro x hx
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hn]
    show (P - Q).eval (f i) = 0
    rw [Polynomial.eval_sub, sub_eq_zero]
    exact h i
  have bound : d + 1 ≤ d := calc
    d + 1 = (Finset.univ.image f).card := by
      rw [Finset.card_image_of_injective _ hf]
      simp
    _ ≤ (P - Q).roots.toFinset.card := Finset.card_le_card hs
    _ ≤ (P - Q).roots.card := Multiset.toFinset_card_le _
    _ ≤ (P - Q).natDegree := Polynomial.card_roots' _
    _ ≤ max P.natDegree Q.natDegree := Polynomial.natDegree_sub_le _ _
    _ ≤ d := max_le hp hq
  exact Nat.not_succ_le_self d bound
#print axioms polynomial_eq_of_samples
end Q473Plus.Effect.Payload.HilbertSingle
