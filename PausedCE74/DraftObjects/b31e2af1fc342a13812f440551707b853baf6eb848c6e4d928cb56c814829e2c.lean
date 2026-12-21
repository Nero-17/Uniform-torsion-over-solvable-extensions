import CadConjugacy

namespace Q473Plus.Cad

theorem degree_actual_card09 {X G : Type} [Group G] {d : ℕ}
    (deg : X → ℕ) (bound : ∀ x, deg x ≤ d) (L : X → Subgroup G)
    (fixed : ∀ j : Fin (d+1), Nonempty {x // deg x = j.val} →
      FiniteClasses (fun x : {x // deg x = j.val} => L x.val) Set.univ) :
    ∃ (R : Fin (d+1) → Finset X) (T : Finset X),
      (∀ j, ∀ y ∈ R j, deg y = j.val) ∧
      (∀ j, IsEmpty {x // deg x = j.val} → R j = ∅) ∧
      T.card ≤ ∑ j, (R j).card ∧
      ∀ x, ∃ y ∈ T, deg y = deg x ∧ ∃ a : G,
        (L x).map (MulAut.conj a).toMonoidHom = L y := by
  classical
  have layer : ∀ j : Fin (d+1), ∃ S : Finset X,
      (∀ y ∈ S, deg y = j.val) ∧
      ∀ x, deg x = j.val → ∃ y ∈ S, ∃ a : G,
        (L x).map (MulAut.conj a).toMonoidHom = L y := by
    intro j
    by_cases h : Nonempty {x // deg x = j.val}
    · obtain ⟨U, fin, _, cover⟩ := actual_specialization_representatives473
        (fun x : {x // deg x = j.val} => L x.val) Set.univ (fixed j h)
      refine ⟨fin.toFinset.image Subtype.val, ?_, ?_⟩
      · intro y hy
        obtain ⟨z, _, rfl⟩ := Finset.mem_image.mp hy
        exact z.property
      intro x hx
      obtain ⟨y, hy, a, ha⟩ := cover ⟨x,hx⟩ (Set.mem_univ _)
      exact ⟨y.val, Finset.mem_image.mpr ⟨y, fin.mem_toFinset.mpr hy, rfl⟩, a, ha⟩
    · exact ⟨∅, by simp, fun x hx => False.elim (h ⟨⟨x,hx⟩⟩)⟩
  choose R degree cover using layer
  refine ⟨R, Finset.univ.biUnion R, degree, ?_, by apply Finset.card_biUnion_le, ?_⟩
  · intro j hj
    apply Finset.eq_empty_of_forall_notMem
    intro x hx
    exact hj.false ⟨x, degree j x hx⟩
  intro x
  let j : Fin (d+1) := ⟨deg x, Nat.lt_succ_of_le (bound x)⟩
  obtain ⟨y, hy, a, ha⟩ := cover j x rfl
  exact ⟨y, Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ _, hy⟩, degree j y hy, a, ha⟩

end Q473Plus.Cad
