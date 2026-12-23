import Mathlib

namespace Q473.Branches2532
open Filter Topology

theorem commonOpen {X I Y : Type*} [TopologicalSpace X] [Finite I]
    (η : X) (dense : Dense ({η} : Set X))
    (fiber : I → X → Set Y) (degree : I → ℕ)
    (sep : ∀ i, ∀ᶠ x in 𝓝 η, Nonempty (fiber i x ≃ Fin (degree i)))
    (apart : ∀ i j, i ≠ j → ∀ᶠ x in 𝓝 η, Disjoint (fiber i x) (fiber j x)) :
    ∃ U : Set X, IsOpen U ∧ Dense U ∧ ∀ x ∈ U,
      (∀ i, Nat.card (fiber i x) = degree i) ∧
      (∀ i j, i ≠ j → Disjoint (fiber i x) (fiber j x)) := by
  have hd : ∀ᶠ x in 𝓝 η, ∀ i j, i ≠ j → Disjoint (fiber i x) (fiber j x) := by
    refine eventually_all.mpr fun i => eventually_all.mpr fun j => ?_
    by_cases h : i = j
    · exact Eventually.of_forall fun _ hne => False.elim (hne h)
    · exact (apart i j h).mono fun _ hx _ => hx
  have hc : ∀ᶠ x in 𝓝 η, ∀ i, Nat.card (fiber i x) = degree i := by
    refine eventually_all.mpr fun i => (sep i).mono ?_
    rintro x ⟨e⟩
    simpa using Nat.card_congr e
  obtain ⟨U, hU, ho, hη⟩ := mem_nhds_iff.mp (hc.and hd)
  exact ⟨U, ho, dense.mono (Set.singleton_subset_iff.mpr hη), fun _ hx => hU hx⟩

end Q473.Branches2532