import Mathlib.Topology.Compactness.Compact
import Mathlib.Data.Finset.Lattice.Fold

namespace Q473Plus.Cad

/-- Take the ambient space to be the compact monodromy group. The openness
of the kernel intersection is only required in the kernel topology. -/
theorem towerPeriod25Fixed {D : Type*} [TopologicalSpace D] [CompactSpace D]
    (N H S : Set D) (level : ℕ → Set D)
    (kernelClosed : IsClosed N)
    (relativeOpen : IsOpen ((Subtype.val : N → D) ⁻¹' H))
    (stabilizerOpen : IsOpen S) (preserved : H ⊆ S)
    (closed : ∀ j, IsClosed (level j)) (descending : Antitone level)
    (limit : (⋂ j, level j) = H) :
    ∃ b : ℕ, ∀ j ≥ b, level j ⊆ S ∧ N ∩ level j = N ∩ H := by
  obtain ⟨U, hU, eq⟩ := isOpen_induced_iff.mp relativeOpen
  have agree (x : D) (hx : x ∈ N) : x ∈ U ↔ x ∈ H :=
    Set.ext_iff.mp eq ⟨x, hx⟩
  have compact : IsCompact (Sᶜ ∪ (N ∩ Uᶜ)) :=
    stabilizerOpen.isClosed_compl.isCompact.union
      (kernelClosed.inter hU.isClosed_compl).isCompact
  have cover : Sᶜ ∪ (N ∩ Uᶜ) ⊆ ⋃ i, (level i)ᶜ := by
    intro x hx
    by_contra miss
    have h : x ∈ H := by
      rw [← limit]
      exact Set.mem_iInter.mpr fun i => by
        by_contra hi
        exact miss (Set.mem_iUnion.mpr ⟨i, hi⟩)
    rcases hx with hs | ⟨hn, hu⟩
    · exact hs (preserved h)
    · exact hu ((agree x hn).mpr h)
  obtain ⟨t, ht⟩ := compact.elim_finite_subcover
    (fun i => (level i)ᶜ) (fun i => (closed i).isOpen_compl) cover
  refine ⟨t.sup id, ?_⟩
  intro j hj
  have avoid (x : D) (hx : x ∈ level j) (bad : x ∈ Sᶜ ∪ (N ∩ Uᶜ)) : False := by
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp (ht bad)
    obtain ⟨hit, outside⟩ := Set.mem_iUnion.mp hi
    have le : i ≤ t.sup id := Finset.le_sup (f := id) hit
    exact outside (descending (le.trans hj) hx)
  refine ⟨?_, Set.Subset.antisymm ?_ ?_⟩
  · intro x hx
    by_contra hs
    exact avoid x hx (Or.inl hs)
  · rintro x ⟨hn, hx⟩
    refine ⟨hn, (agree x hn).mp ?_⟩
    by_contra hu
    exact avoid x hx (Or.inr ⟨hn, hu⟩)
  · rintro x ⟨hn, hx⟩
    rw [← limit] at hx
    exact ⟨hn, Set.mem_iInter.mp hx j⟩

end Q473Plus.Cad
