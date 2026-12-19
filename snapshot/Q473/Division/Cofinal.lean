import Mathlib

namespace Q473.Division

/-- An open subgroup containing the intersection of a descending sequence
of closed subgroups in a compact space already contains a finite level. -/
theorem exists_level_le_open {G : Type*} [Group G] [TopologicalSpace G] [CompactSpace G]
    (N : ℕ → Subgroup G) (hN : Antitone N)
    (hclosed : ∀ i, IsClosed (N i : Set G))
    (H : Subgroup G) (hopen : IsOpen (H : Set G)) (hle : (⨅ i, N i) ≤ H) :
    ∃ i, N i ≤ H := by
  change ∃ i, (N i : Set G) ⊆ (H : Set G)
  refine exists_subset_nhds_of_compactSpace (V := fun i => (N i : Set G))
    (U := (H : Set G)) ?_ hclosed ?_
  · intro i j
    exact ⟨max i j, hN (le_max_left i j), hN (le_max_right i j)⟩
  · apply hopen.mem_nhdsSet.mpr
    intro x hx
    exact hle (Subgroup.mem_iInf.mpr (Set.mem_iInter.mp hx))

end Q473.Division
