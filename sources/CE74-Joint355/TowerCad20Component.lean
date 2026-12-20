import Mathlib
namespace Q473Plus.Cad
open Set

theorem dense_union_or {X : Type*} [TopologicalSpace X] [IrreducibleSpace X]
    {s t : Set X} (h : Dense (s ∪ t)) : Dense s ∨ Dense t := by
  by_contra hn
  have hs : (closure s)ᶜ.Nonempty := by
    by_contra he
    exact hn (.inl (fun x => by by_contra hx; exact he ⟨x, hx⟩))
  have ht : (closure t)ᶜ.Nonempty := by
    by_contra he
    exact hn (.inr (fun x => by by_contra hx; exact he ⟨x, hx⟩))
  obtain ⟨x, _, hxs, hxt⟩ :=
    (show IsPreirreducible (Set.univ : Set X) from
      (IrreducibleSpace.isIrreducible_univ X).2)
      _ _ isClosed_closure.isOpen_compl
      isClosed_closure.isOpen_compl (by simpa using hs) (by simpa using ht)
  have hx : x ∈ closure (s ∪ t) := h x
  rw [closure_union] at hx
  exact hx.elim hxs hxt

theorem dense_finite_incidence {ι X : Type*} [Finite ι] [TopologicalSpace X]
    [IrreducibleSpace X] (A : ι → Set X) (h : Dense (⋃ i, A i)) :
    ∃ i, Dense (A i) := by
  classical
  letI := Fintype.ofFinite ι
  suffices ∀ s : Finset ι, Dense (⋃ i ∈ s, A i) → ∃ i, Dense (A i) by
    apply this Finset.univ
    simpa using h
  intro s
  induction s using Finset.induction_on with
  | empty =>
    intro he
    obtain ⟨x⟩ := (inferInstance : Nonempty X)
    have hx : x ∈ closure (⋃ i ∈ (∅ : Finset ι), A i) := he x
    simp at hx
  | @insert i s _ ih =>
    intro hi
    rw [Finset.set_biUnion_insert] at hi
    rcases dense_union_or hi with hi | hs
    · exact ⟨i, hi⟩
    · exact ih hs

end Q473Plus.Cad
