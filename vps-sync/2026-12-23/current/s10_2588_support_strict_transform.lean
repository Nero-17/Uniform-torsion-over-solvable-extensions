import Mathlib
open AlgebraicGeometry CategoryTheory Set
namespace Q473.CE74.S102588

theorem retained_prime {Y X : Scheme} (π : Y ⟶ X)
    (e : OpenPartialHomeomorph Y X)
    (agree : ∀ y ∈ e.source, π.base y = e y)
    (η : Y) (ξ : X) (hη : η ∈ e.source) (orbit : e η = ξ)
    (D : Set Y) (C : Set X)
    (hD : closure ({η} : Set Y) = D) (hC : closure ({ξ} : Set X) = C) :
    D = closure (e.source ∩ π.base ⁻¹' C) ∧
    π.base η = ξ ∧ e.symm ξ = η ∧ η ∈ D ∩ e.source ∧
    ¬ (D ⊆ e.sourceᶜ) := by
  have hπ : π.base η = ξ := (agree η hη).trans orbit
  have hi : e.symm ξ = η := by rw [← orbit, e.left_inv hη]
  have hd : η ∈ D := by rw [← hD]; exact subset_closure (by simp)
  have hc : ξ ∈ C := by rw [← hC]; exact subset_closure (by simp)
  refine ⟨?_, hπ, hi, ⟨hd, hη⟩, fun h => (h hd) hη⟩
  apply le_antisymm
  · rw [← hD]
    apply closure_mono
    exact singleton_subset_iff.mpr ⟨hη, show π.base η ∈ C by rw [hπ]; exact hc⟩
  · apply closure_minimal _ (by rw [← hD]; exact isClosed_closure)
    rintro y ⟨hy, hyC⟩
    have hm : e y ∈ C := by rw [← agree y hy]; exact hyC
    rw [← hC] at hm
    have hcont : ContinuousAt e.symm (e y) :=
      e.symm.continuousAt (e.map_source hy)
    have hmem : e.symm (e y) ∈ closure (e.symm '' ({ξ} : Set X)) :=
      by
        rw [mem_closure_iff_nhds] at hm ⊢
        intro s hs
        obtain ⟨z, hz, hzξ⟩ := hm _ (hcont hs)
        exact ⟨e.symm z, hz, z, hzξ, rfl⟩
    rw [e.left_inv hy, Set.image_singleton, hi, hD] at hmem
    exact hmem

end Q473.CE74.S102588
