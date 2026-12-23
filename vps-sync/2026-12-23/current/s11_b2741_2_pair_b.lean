import Mathlib

namespace Q473.CE74.Period2741

open Set

/-- Local finiteness expresses closed discreteness of the integral lattice.
Use neighbourhoods indexed by ambient points to cover the stabiliser. -/
theorem finite_intersection {G : Type*} [TopologicalSpace G]
    (K L : Set G) (compact : IsCompact K)
    (lattice : ∀ x : G, ∃ U : Set G, IsOpen U ∧ x ∈ U ∧ (U ∩ L).Finite) :
    (K ∩ L).Finite := by
  choose U hopen hmem hfin using lattice
  obtain ⟨s, hs⟩ := compact.elim_finite_subcover U hopen
    (fun x _ => mem_iUnion.mpr ⟨x, hmem x⟩)
  have hf : (⋃ i ∈ (↑s : Set G), U i ∩ L).Finite :=
    s.finite_toSet.biUnion (fun i _ => hfin i)
  apply hf.subset
  rintro x ⟨hx, hl⟩
  obtain ⟨i, hi⟩ := mem_iUnion.mp (hs hx)
  obtain ⟨his, hu⟩ := mem_iUnion.mp hi
  exact mem_iUnion.mpr ⟨i, mem_iUnion.mpr ⟨his, hu, hl⟩⟩

theorem nonconstant {G A : Type*} [TopologicalSpace G]
    (K L M : Set G) (adj : G → A) (constantPeriod : Prop)
    (compact : IsCompact K)
    (lattice : ∀ x : G, ∃ U : Set G, IsOpen U ∧ x ∈ U ∧ (U ∩ L).Finite)
    (integral : M ⊆ L) (fixes : constantPeriod → M ⊆ K)
    (positive : (adj '' M).Infinite) : ¬ constantPeriod := by
  intro h
  have hm : M.Finite := (finite_intersection K L compact lattice).subset
    (fun _ hx => ⟨fixes h hx, integral hx⟩)
  exact positive (hm.image adj)

end Q473.CE74.Period2741
