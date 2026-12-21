import Mathlib
namespace Q473Plus.Lie.Grid.Model

theorem moment_bound94 {P I E : Type} [Field E] [Fintype P]
    (a : P → I → E) (ha : Function.Injective a) (c : P → E)
    (mom : ∀ i : List I, i.length ≤ Fintype.card P → ∑ r, (i.map (a r)).prod * c r = 0) (p : P) : c p = 0 := by
  classical
  have aux (s : Finset P) (d : P → E)
      (van : ∀ i : List I, i.length ≤ s.card → ∑ r, (i.map (a r)).prod * d r = 0)
      (supp : ∀ r, r ≠ p → r ∉ s → d r = 0) : d p = 0 := by
    induction s using Finset.induction_on generalizing d with
    | empty =>
      have z := van [] (by simp)
      rw [Finset.sum_eq_single p] at z
      · simpa using z
      · intro r _ h
        rw [supp r h (by simp),mul_zero]
      · simp
    | @insert r s hr ih =>
      rw [Finset.card_insert_of_notMem hr] at van
      by_cases h : r = p
      · apply ih d (fun i hi => van i (by omega))
        intro x hx hs
        exact supp x hx (by simp [h,hx,hs])
      have ne : ∃ j, a p j ≠ a r j := by
        by_contra! eq
        exact h (ha (funext eq)).symm
      obtain ⟨j,hj⟩ := ne
      let e := fun x => (a x j - a r j) * d x
      have ve (i : List I) (hi : i.length ≤ s.card) : ∑ x, (i.map (a x)).prod * e x = 0 := by
        calc
          _ = (∑ x, ((j::i).map (a x)).prod * d x) -
              a r j * (∑ x, (i.map (a x)).prod * d x) := by
            rw [Finset.mul_sum,← Finset.sum_sub_distrib]
            apply Finset.sum_congr rfl
            intro x _
            simp only [e,List.map_cons,List.prod_cons]
            ring
          _ = 0 := by rw [van (j::i) (by simpa using hi),van i (by omega),mul_zero,sub_zero]
      have se (x : P) (hx : x ≠ p) (hs : x ∉ s) : e x = 0 := by
        by_cases eq : x = r
        · simp [e,eq]
        · simp [e,supp x hx (by simp [eq,hs])]
      exact (mul_eq_zero.mp (ih e ve se)).resolve_left (sub_ne_zero.mpr hj)
  exact aux Finset.univ c (by simpa using mom) (by simp)

#print axioms moment_bound94
end Q473Plus.Lie.Grid.Model
