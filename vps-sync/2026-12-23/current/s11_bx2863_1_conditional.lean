import Mathlib
open Set
namespace Q473.CE74.BX2863
theorem collect {S G : Type*} [TopologicalSpace S] [IrreducibleSpace S]
    [Group G] [TopologicalSpace G] (d : ℕ)
    (bad : ℕ → Set S) (reps : ℕ → Finset (Subgroup G))
    (hc : ∀ e ∈ Finset.Icc 1 d, IsClosed (bad e))
    (hp : ∀ e ∈ Finset.Icc 1 d, bad e ≠ univ) :
    ∃ Z : Set S, IsClosed Z ∧ Z ≠ univ ∧
      (∀ e ∈ Finset.Icc 1 d, bad e ⊆ Z) ∧
      ∃ N : ℕ, ∀ e ∈ Finset.Icc 1 d, ∀ H ∈ reps e, IsOpen (H : Set G) →
        ∀ g : G, (H.map (MulAut.conj g).toMonoidHom).index ≤ N := by
  classical
  have aux (s : Finset ℕ) (hs : s ⊆ Finset.Icc 1 d) :
      ∃ Z : Set S, IsClosed Z ∧ Z ≠ univ ∧ ∀ e ∈ s, bad e ⊆ Z := by
    induction s using Finset.induction_on with
    | empty => exact ⟨∅, isClosed_empty, empty_ne_univ, by simp⟩
    | @insert a t ha ih =>
      obtain ⟨Z, hZ, hz, ht⟩ := ih (Finset.Subset.trans (Finset.subset_insert a t) hs)
      have he := hs (Finset.mem_insert_self a t)
      refine ⟨bad a ∪ Z, (hc a he).union hZ, ?_, ?_⟩
      · intro h
        have ne (A : Set S) (hA : A ≠ univ) : Aᶜ.Nonempty := by
          by_contra hn
          apply hA
          exact Set.eq_univ_of_forall (fun x => by
            by_contra hx
            exact hn ⟨x, hx⟩)
        have meet := PreirreducibleSpace.isPreirreducible_univ (bad a)ᶜ Zᶜ
          (hc a he).isOpen_compl hZ.isOpen_compl
          (by simpa using ne _ (hp a he)) (by simpa using ne _ hz)
        have meet' : ((bad a)ᶜ ∩ Zᶜ).Nonempty := by simpa [Set.inter_assoc] using meet
        obtain ⟨x, hxa, hxz⟩ := meet'
        have hx : x ∈ bad a ∪ Z := by rw [h]; exact Set.mem_univ _
        exact Or.elim hx hxa hxz
      · intro e he'
        rcases Finset.mem_insert.mp he' with rfl | h
        · exact subset_union_left
        · exact (ht e h).trans subset_union_right
  obtain ⟨Z, hZ, hz, ht⟩ := aux (Finset.Icc 1 d) (by exact fun _ h => h)
  refine ⟨Z, hZ, hz, ht, (Finset.Icc 1 d).sup (fun e => (reps e).sup Subgroup.index), ?_⟩
  intro e he H hh _ g
  have hi : (H.map (MulAut.conj g).toMonoidHom).index = H.index := Subgroup.index_map_equiv (H := H) (MulAut.conj g)
  rw [hi]
  exact (Finset.le_sup (f := Subgroup.index) hh).trans
    (Finset.le_sup (f := fun e => (reps e).sup Subgroup.index) he)
end Q473.CE74.BX2863
