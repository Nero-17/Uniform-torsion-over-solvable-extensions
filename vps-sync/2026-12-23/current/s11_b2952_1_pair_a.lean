import Mathlib

namespace Q473.Branch2952
open Set

variable {X : Type*} [TopologicalSpace X] [IrreducibleSpace X]

private theorem meet {U V : Set X} (u : IsOpen U) (v : IsOpen V)
    (a : U.Nonempty) (b : V.Nonempty) : (U ∩ V).Nonempty := by
  have h := PreirreducibleSpace.isPreirreducible_univ U V u v
    (by simpa using a) (by simpa using b)
  simpa [Set.inter_assoc] using h

/-- The branches are the irreducible components of the configuration closure.
Density on a branch and dominance are expressed by meeting every nonempty open. -/
theorem selectBranch {I : Type*} [Fintype I]
    (C : I → Type*) [∀ i, TopologicalSpace (C i)] [∀ i, IrreducibleSpace (C i)]
    (f : ∀ i, C i → X) (hf : ∀ i, Continuous (f i))
    (points : ∀ i, Set (C i))
    (denseConfig : ∀ V : ∀ i, Set (C i), (∀ i, IsOpen (V i)) →
      (∃ i, (V i).Nonempty) → ∃ i, (V i ∩ points i).Nonempty)
    (covering : ∀ U : Set X, IsOpen U → U.Nonempty →
      ∃ i, ∃ c ∈ points i, f i c ∈ U) :
    ∃ i, (∀ V : Set (C i), IsOpen V → V.Nonempty → (V ∩ points i).Nonempty) ∧
      ∀ V : Set (C i), IsOpen V → V.Nonempty →
      ∀ U : Set X, IsOpen U → U.Nonempty → ∃ c ∈ V ∩ points i, f i c ∈ U := by
  classical
  have hp (i : I) (V : Set (C i)) (hv : IsOpen V) (nv : V.Nonempty) :
      (V ∩ points i).Nonempty := by
    let W : ∀ j, Set (C j) := fun j => if e : i = j then e ▸ V else ∅
    have hw (j : I) : IsOpen (W j) := by
      by_cases e : i = j
      · subst j
        simpa [W] using hv
      · simpa [W, e] using (isOpen_empty : IsOpen (∅ : Set (C j)))
    obtain ⟨j, hj⟩ := denseConfig W hw ⟨i, by simpa [W] using nv⟩
    by_cases e : i = j
    · subst j
      simpa [W] using hj
    · simp [W, e] at hj
  have dom : ∃ i, ∀ U : Set X, IsOpen U → U.Nonempty → ∃ c, f i c ∈ U := by
    by_contra h
    push_neg at h
    choose W hw hn avoid using h
    have aux (s : Finset I) : ∃ V : Set X, IsOpen V ∧ V.Nonempty ∧
        ∀ i ∈ s, V ⊆ W i := by
      induction s using Finset.induction_on with
      | empty => exact ⟨univ, isOpen_univ, Set.univ_nonempty, by simp⟩
      | @insert i s _ ih =>
        obtain ⟨V, hv, nv, sub⟩ := ih
        refine ⟨W i ∩ V, (hw i).inter hv, meet (hw i) hv (hn i) nv, ?_⟩
        intro j hj
        rcases Finset.mem_insert.mp hj with rfl | hj
        · exact inter_subset_left
        · exact inter_subset_right.trans (sub j hj)
    obtain ⟨V, hv, nv, sub⟩ := aux Finset.univ
    obtain ⟨i, c, _, hc⟩ := covering V hv nv
    exact avoid i c (sub i (Finset.mem_univ i) hc)
  obtain ⟨i, hi⟩ := dom
  refine ⟨i, hp i, ?_⟩
  intro V hv nv U hu nu
  obtain ⟨c, hc⟩ := hi U hu nu
  have ho := hu.preimage (hf i)
  obtain ⟨d, ⟨hd, he⟩, hm⟩ := hp i _ (hv.inter ho) (meet hv ho nv ⟨c, hc⟩)
  exact ⟨d, ⟨hd, hm⟩, he⟩

end Q473.Branch2952
