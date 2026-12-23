import Mathlib

open Set TopologicalSpace
namespace Q473Plus.Effect.FiniteProof.Chart923

variable {X : Type*} [TopologicalSpace X] [NoetherianSpace X]

/-- The chart is chosen on the current closed set. Its complement in that
set is the next closed remainder. No numerical dimension is required. -/
theorem stratifyClosed (P : Set X → Prop)
    (step : ∀ C : Set X, IsClosed C → C.Nonempty →
      ∃ U : Set X, IsOpen U ∧ (C ∩ U).Nonempty ∧ P (C ∩ U))
    (C : Set X) (hc : IsClosed C) :
    ∃ S : Set (Set X), S.Finite ∧
      (∀ T ∈ S, T.Nonempty ∧ IsLocallyClosed T ∧ P T) ∧
      S.Pairwise Disjoint ∧ ⋃₀ S = C := by
  classical
  let R (O : Opens X) := (O : Set X)ᶜ
  have aux (O : Opens X) :
      ∃ S : Set (Set X), S.Finite ∧
        (∀ T ∈ S, T.Nonempty ∧ IsLocallyClosed T ∧ P T) ∧
        S.Pairwise Disjoint ∧ ⋃₀ S = R O := by
    have wf : WellFounded ((· > ·) : Opens X → Opens X → Prop) := wellFounded_gt
    induction O using wf.induction with
    | h O ih =>
      by_cases hn : (R O).Nonempty
      · have hcl : IsClosed (R O) := O.isOpen.isClosed_compl
        obtain ⟨U, hu, hne, hp⟩ := step (R O) hcl hn
        let O' : Opens X := ⟨(O : Set X) ∪ U, O.isOpen.union hu⟩
        have hlt : O < O' := by
          refine lt_of_le_not_ge (fun _ h => Or.inl h) ?_
          obtain ⟨x, hx, hxU⟩ := hne
          exact fun h => hx (h (show x ∈ O' from Or.inr hxU))
        obtain ⟨S, hf, hg, hd, hcov⟩ := ih O' hlt
        let A := R O ∩ U
        have apart (T : Set X) (ht : T ∈ S) : Disjoint A T := by
          refine Set.disjoint_left.mpr ?_
          intro z hz hzt
          have hr : z ∈ R O' := by
            rw [← hcov]
            exact Set.mem_sUnion.mpr ⟨T, ht, hzt⟩
          exact hr (Or.inr hz.2)
        refine ⟨insert A S, hf.insert A, ?_, ?_, ?_⟩
        · intro T ht
          rcases Set.mem_insert_iff.mp ht with rfl | hm
          · exact ⟨hne, hcl.isLocallyClosed.inter hu.isLocallyClosed, hp⟩
          · exact hg T hm
        · intro T ht V hv htv
          rcases Set.mem_insert_iff.mp ht with rfl | ht'
          · rcases Set.mem_insert_iff.mp hv with rfl | hv'
            · exact (htv rfl).elim
            · exact apart V hv'
          · rcases Set.mem_insert_iff.mp hv with rfl | hv'
            · exact (apart T ht').symm
            · exact hd ht' hv' htv
        · rw [Set.sUnion_insert, hcov]
          change R O ∩ U ∪ ((O : Set X) ∪ U)ᶜ = R O
          unfold R
          ext z
          simp only [Set.mem_union, Set.mem_inter_iff, Set.mem_compl_iff]
          tauto
      · have he : R O = ∅ := Set.not_nonempty_iff_eq_empty.mp hn
        exact ⟨∅, Set.finite_empty, by simp, by intro T ht; exact ht.elim, by simp [he]⟩
  let O : Opens X := ⟨Cᶜ, hc.isOpen_compl⟩
  have eq : R O = C := compl_compl C
  simpa only [eq] using aux O

theorem stratifyBase (P : Set X → Prop)
    (step : ∀ C : Set X, IsClosed C → C.Nonempty →
      ∃ U : Set X, IsOpen U ∧ (C ∩ U).Nonempty ∧ P (C ∩ U)) :
    ∃ S : Set (Set X), S.Finite ∧
      (∀ T ∈ S, T.Nonempty ∧ IsLocallyClosed T ∧ P T) ∧
      S.Pairwise Disjoint ∧ ⋃₀ S = Set.univ :=
  stratifyClosed P step _ isClosed_univ

end Q473Plus.Effect.FiniteProof.Chart923
