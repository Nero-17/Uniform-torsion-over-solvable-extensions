import AtlasStrat22Rank

namespace Q473Plus.Effect.FiniteProof.Strat22

theorem reachableHeight90 {α : Type*} {r : α → α → Prop}
    (wf : WellFounded r) (reachable : α → Prop) (children : α → Finset α)
    (closed : ∀ a, reachable a → ∀ b ∈ children a, reachable b)
    (drop : ∀ a, reachable a → ∀ b ∈ children a, r b a) :
    ∃ h : α → ℕ, (∀ a, reachable a → ∀ b ∈ children a,
      reachable b ∧ h b < h a) ∧
      (∀ a, reachable a → (h a = 0 ↔ children a = ∅)) ∧
      ∀ a, ¬ reachable a → h a = 0 := by
  classical
  let step : ∀ a : α, (∀ b, r b a → ℕ) → ℕ := fun a recHeight =>
    if ha : reachable a then
      (children a).attach.sup (fun b => recHeight b.val (drop a ha b.val b.property) + 1)
    else 0
  let h : α → ℕ := wf.fix (C := fun _ => ℕ) step
  have he (a : α) : h a = step a (fun b _ => h b) :=
    WellFounded.fix_eq (C := fun _ => ℕ) wf step a
  have descend (a : α) (ha : reachable a) (b : α) (hb : b ∈ children a) :
      reachable b ∧ h b < h a := by
    refine ⟨closed a ha b hb, ?_⟩
    rw [he a]
    unfold step
    rw [dif_pos ha]
    exact Finset.le_sup (f := fun i : ↥(children a) => h i.val + 1)
      (Finset.mem_attach (children a) ⟨b,hb⟩)
  refine ⟨h, descend, ?_, ?_⟩
  · intro a ha
    constructor
    · intro hz
      by_contra hn
      obtain ⟨b,hb⟩ := Finset.nonempty_iff_ne_empty.mpr hn
      have ht := (descend a ha b hb).2
      rw [hz] at ht
      exact Nat.not_lt_zero _ ht
    · intro empty
      rw [he a]
      unfold step
      rw [dif_pos ha]
      apply Nat.eq_zero_of_le_zero
      apply Finset.sup_le
      intro i _
      have hn : (children a).Nonempty := ⟨i.val, i.property⟩
      exact (Finset.nonempty_iff_ne_empty.mp hn empty).elim
  · intro a ha
    rw [he a]
    unfold step
    rw [dif_neg ha]

#print axioms reachableHeight90
end Q473Plus.Effect.FiniteProof.Strat22
