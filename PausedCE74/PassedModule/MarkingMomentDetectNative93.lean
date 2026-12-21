import Mathlib
namespace Q473Plus.Lie.Grid.Model

theorem moment_detect93 {P I E : Type} [Field E] [Fintype P]
    (a : P → I → E) (ha : Function.Injective a) (c : P → E)
    (mom : ∀ i : List I, ∑ r, (i.map (a r)).prod * c r = 0) (p : P) : c p = 0 := by
  classical
  have aux (s : Finset P) (d : P → E)
      (van : ∀ i : List I, ∑ r, (i.map (a r)).prod * d r = 0)
      (supp : ∀ r, r ≠ p → r ∉ s → d r = 0) : d p = 0 := by
    induction s using Finset.induction_on generalizing d with
    | empty =>
      have z := van []
      rw [Finset.sum_eq_single p] at z
      · simpa using z
      · intro r _ h
        rw [supp r h (by simp),mul_zero]
      · simp
    | @insert r s hr ih =>
      by_cases h : r = p
      · apply ih d van
        intro x hx hs
        exact supp x hx (by simp [h,hx,hs])
      have ne : ∃ j, a p j ≠ a r j := by
        by_contra! eq
        exact h (ha (funext eq)).symm
      obtain ⟨j,hj⟩ := ne
      let e := fun x => (a x j - a r j) * d x
      have ve (i : List I) : ∑ x, (i.map (a x)).prod * e x = 0 := by
        calc
          _ = (∑ x, ((j::i).map (a x)).prod * d x) -
              a r j * (∑ x, (i.map (a x)).prod * d x) := by
            rw [Finset.mul_sum,← Finset.sum_sub_distrib]
            apply Finset.sum_congr rfl
            intro x _
            simp only [e,List.map_cons,List.prod_cons]
            ring
          _ = 0 := by rw [van,van,mul_zero,sub_zero]
      have se (x : P) (hx : x ≠ p) (hs : x ∉ s) : e x = 0 := by
        by_cases eq : x = r
        · simp [e,eq]
        · simp [e,supp x hx (by simp [eq,hs])]
      exact (mul_eq_zero.mp (ih e ve se)).resolve_left (sub_ne_zero.mpr hj)
  exact aux Finset.univ c mom (by simp)

#print axioms moment_detect93
end Q473Plus.Lie.Grid.Model
