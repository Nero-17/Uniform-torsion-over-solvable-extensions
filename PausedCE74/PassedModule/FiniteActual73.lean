import ActualInitial68

namespace Q473Plus.Lie.Grid.Model
open Greenberg Matrix NormedSpace
variable {p d : ℕ} [Fact p.Prime] {T : Type}
  [NormedRing T] [NormedAlgebra ℚ_[p] T] [CompleteSpace T]
  (ι : Mat d p →+* T) (U : Subgroup (Mat d p)ˣ)

private theorem original_support73 (S : Set (Mat d p)) (X : Mat d p)
    (hX : X ∈ Submodule.span ℤ_[p] S) :
    ∃ s : Finset (Mat d p), (↑s : Set (Mat d p)) ⊆ S ∧
      X ∈ Submodule.span ℤ_[p] (↑s : Set (Mat d p)) := by
  classical
  induction hX using Submodule.span_induction with
  | mem x hx =>
    refine ⟨{x}, ?_, Submodule.subset_span (by simp)⟩
    simpa using hx
  | zero => exact ⟨∅, by simp, Submodule.zero_mem _⟩
  | add x y _ _ hx hy =>
    obtain ⟨s, hs, hxs⟩ := hx
    obtain ⟨t, ht, hyt⟩ := hy
    refine ⟨s ∪ t, ?_, ?_⟩
    · rw [Finset.coe_union]
      exact Set.union_subset hs ht
    · rw [Finset.coe_union]
      exact Submodule.add_mem _ (Submodule.span_mono Set.subset_union_left hxs)
        (Submodule.span_mono Set.subset_union_right hyt)
  | smul a x _ hx =>
    obtain ⟨s, hs, hxs⟩ := hx
    exact ⟨s, hs, Submodule.smul_mem _ a hxs⟩

theorem finite_actual73 (cont : Continuous ι) :
    ∃ (n : ℕ) (r : Fin n → Mat d p),
      Set.range r ⊆ actualGenerators68 ι U ∧
      Submodule.span ℤ_[p] (Set.range r) = actualLogLattice ι U ∧
      ∀ i, ∃ g : U, ∀ k : ℕ, exp (ι ((p : ℤ_[p]) ^ k • r i)) =
        ι (g ^ (p ^ (k + (2*d^2+12)))).val.val := by
  classical
  have fg : (actualLogLattice ι U).FG := IsNoetherian.noetherian _
  obtain ⟨b, hb⟩ := fg
  have aux : ∀ x : ↥b, ∃ s : Finset (Mat d p),
      (↑s : Set (Mat d p)) ⊆ actualGenerators68 ι U ∧
      x.val ∈ Submodule.span ℤ_[p] (↑s : Set (Mat d p)) := by
    intro x
    apply original_support73
    rw [actualGenerators_span68, ← hb]
    exact Submodule.subset_span x.property
  choose supports hsub hmem using aux
  let s := Finset.univ.biUnion supports
  have hs : (↑s : Set (Mat d p)) ⊆ actualGenerators68 ι U := by
    intro x hx
    obtain ⟨i, _, hi⟩ := Finset.mem_biUnion.mp hx
    exact hsub i hi
  have hspan : Submodule.span ℤ_[p] (↑s : Set (Mat d p)) = actualLogLattice ι U := by
    apply le_antisymm
    · rw [← actualGenerators_span68]
      exact Submodule.span_mono hs
    · rw [← hb]
      apply Submodule.span_le.mpr
      intro x hx
      let i : ↥b := ⟨x,hx⟩
      have inc : (↑(supports i) : Set (Mat d p)) ⊆ (↑s : Set (Mat d p)) := by
        intro y hy
        exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, hy⟩
      exact Submodule.span_mono inc (hmem i)
  let e := (Fintype.equivFin ↥s).symm
  let r := fun i => (e i).val
  have hr : Set.range r = (↑s : Set (Mat d p)) := by
    ext x
    constructor
    · rintro ⟨i, rfl⟩
      exact (e i).property
    · intro hx
      obtain ⟨i, hi⟩ := e.surjective ⟨x,hx⟩
      exact ⟨i, congrArg Subtype.val hi⟩
  refine ⟨_, r, ?_, ?_, ?_⟩
  · rw [hr]
    exact hs
  · rw [hr]
    exact hspan
  · intro i
    exact actualGenerators_power68 ι U cont _ (hs (e i).property)

end Q473Plus.Lie.Grid.Model
