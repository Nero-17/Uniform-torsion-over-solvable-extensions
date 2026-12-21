import Mathlib
open Topology
namespace Q473Plus.Cad

theorem fixed_basis117 {G : Type} [Group G] [TopologicalSpace G] [CompactSpace G]
    (U : ℕ → Subgroup G) (down : Antitone U) (op : ∀ n, IsOpen (U n : Set G))
    (cl : ∀ n, IsClosed (U n : Set G)) (sep : ∀ x : G, (∀ n, x ∈ U n) → x = 1) :
    ∀ V ∈ 𝓝 (1 : G), ∃ A : Subgroup G, IsOpen (A : Set G) ∧ (A : Set G) ⊆ V := by
  intro V hv
  obtain ⟨O,ho,hop,h1⟩ := mem_nhds_iff.mp hv
  have cover : Oᶜ ⊆ ⋃ n, (U n : Set G)ᶜ := by
    intro x hx
    by_contra h
    have he : x = 1 := sep x (fun n => by
      by_contra hn
      exact h (Set.mem_iUnion.mpr ⟨n,hn⟩))
    exact hx (he.symm ▸ h1)
  obtain ⟨s,hs⟩ := hop.isClosed_compl.isCompact.elim_finite_subcover
    (fun n => (U n : Set G)ᶜ) (fun n => (cl n).isOpen_compl) cover
  refine ⟨U (s.sup id),op _,?_⟩
  intro x hx
  apply ho
  by_contra hn
  obtain ⟨n,h⟩ := Set.mem_iUnion.mp (hs hn)
  obtain ⟨hi,hm⟩ := Set.mem_iUnion.mp h
  exact hm (down (show n ≤ s.sup id from Finset.le_sup (f := id) hi) hx)

#print axioms fixed_basis117
end Q473Plus.Cad
