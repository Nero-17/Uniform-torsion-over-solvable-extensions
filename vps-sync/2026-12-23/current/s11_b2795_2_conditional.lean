import Mathlib

namespace Q473.CE74.Compact2795

theorem uniform {X : Type*} [TopologicalSpace X] [CompactSpace X]
    (F : ℕ → Type*) [∀ j, TopologicalSpace (F j)] [∀ j, DiscreteTopology (F j)]
    (proj : ∀ j, X → F j) (hc : ∀ j, Continuous (proj j))
    (contained : X → X → ℕ → Prop)
    (cylinder : ∀ H j, ∃ S : Set (F j), ∀ K, contained K H j ↔ proj j K ∈ S)
    (self : ∀ H j, contained H H j)
    (openGroup : X → Prop) (isolated : ∀ H, openGroup H → IsOpen ({H} : Set X))
    (target : X → ℕ → Prop) (existsLevel : ∀ H, ¬ openGroup H → ∃ j, target H j) :
    ∃ (E : Finset X) (N : ℕ), (∀ H ∈ E, openGroup H) ∧
      ∀ K, K ∉ E → ∃ H j, j ≤ N ∧ contained K H j ∧ target H j := by
  classical
  have aux : ∀ H : X, ∃ (U : Set X) (j : ℕ), IsOpen U ∧ H ∈ U ∧
      ∀ K ∈ U, (K = H ∧ openGroup H) ∨ (contained K H j ∧ target H j) := by
    intro H
    by_cases h : openGroup H
    · exact ⟨{H}, 0, isolated H h, rfl, fun _ hk => Or.inl ⟨hk, h⟩⟩
    obtain ⟨j, hj⟩ := existsLevel H h
    obtain ⟨S, hs⟩ := cylinder H j
    exact ⟨proj j ⁻¹' S, j, (isOpen_discrete S).preimage (hc j),
      (hs H).mp (self H j), fun K hk => Or.inr ⟨(hs K).mpr hk, hj⟩⟩
  choose U j ho hm hu using aux
  obtain ⟨s, hs⟩ := isCompact_univ.elim_finite_subcover U ho
    (fun x _ => Set.mem_iUnion.mpr ⟨x, hm x⟩)
  refine ⟨s.filter openGroup, s.sup j, fun _ h => (Finset.mem_filter.mp h).2, ?_⟩
  intro K hk
  obtain ⟨H, hH, hK⟩ := Set.mem_iUnion₂.mp (hs (Set.mem_univ K))
  rcases hu H K hK with ⟨rfl, hop⟩ | good
  · exact (hk (Finset.mem_filter.mpr ⟨hH, hop⟩)).elim
  · exact ⟨H, j H, Finset.le_sup hH, good⟩

end Q473.CE74.Compact2795
