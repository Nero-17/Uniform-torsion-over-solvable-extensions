import Mathlib
namespace Q473.Strata
variable {X : Type*} [TopologicalSpace X]

theorem componentClosed65 (S : Finset (Set X)) (U : Set X) (ho : IsOpen U)
    (hit : ∀ C ∈ S, (C ∩ U).Nonempty) :
    ∀ C ∈ S, IsClosed (Subtype.val ⁻¹' Uᶜ : Set ↥C) ∧
      (Subtype.val ⁻¹' Uᶜ : Set ↥C) ⊂ Set.univ := by
  intro C hc
  obtain ⟨x,hx,hu⟩ := hit C hc
  refine ⟨ho.isClosed_compl.preimage continuous_subtype_val,Set.subset_univ _,?_⟩
  intro h
  exact h (Set.mem_univ (⟨x,hx⟩ : ↥C)) hu

theorem componentMeet65 (S : Finset (Set X)) (U : Set X) (V : Set X → Set X)
    (hirr : ∀ C ∈ S, IsIrreducible C) (ho : IsOpen U)
    (hv : ∀ C ∈ S, IsOpen (V C)) (hit : ∀ C ∈ S, (C ∩ U).Nonempty)
    (localHit : ∀ C ∈ S, (C ∩ V C).Nonempty) :
    ∀ C ∈ S, (C ∩ (U ∩ V C)).Nonempty := by
  intro C hc
  exact (hirr C hc).isPreirreducible U (V C) ho (hv C hc) (hit C hc) (localHit C hc)

theorem componentClosedCover65 (S : Finset (Set X)) (U : Set X)
    (cover : ∀ x : X, ∃ C ∈ S, x ∈ C) :
    ∀ x : ↥(Uᶜ), ∃ C ∈ S, x.val ∈ C := fun x => cover x.val

theorem selectedComponentClosed65 (S : Finset (Set X)) (U : Set X) (ho : IsOpen U)
    (selected : Set X → Prop) (hit : ∀ C ∈ S, selected C → (C ∩ U).Nonempty) :
    ∀ C ∈ S, selected C → IsClosed (Subtype.val ⁻¹' Uᶜ : Set ↥C) ∧
      (Subtype.val ⁻¹' Uᶜ : Set ↥C) ⊂ Set.univ := by
  classical
  intro C hc h
  exact componentClosed65 (S.filter selected) U ho
    (fun A ha => hit A (Finset.mem_filter.mp ha).1 (Finset.mem_filter.mp ha).2)
    C (Finset.mem_filter.mpr ⟨hc,h⟩)
end Q473.Strata
