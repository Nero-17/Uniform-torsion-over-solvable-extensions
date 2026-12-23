import Mathlib

namespace Q473.CE74.R2881B

/-- The arithmetic quotient acts on the cosets of the residue subgroup image.
The degree is the index of the residue subgroup in the absolute Galois group. -/
theorem residueIndex {G A : Type*} [Group G] [Group A]
    (π : G →* A) (hπ : Function.Surjective π) (H : Subgroup G)
    [Finite (G ⧸ H)] (degree : ℕ) (hd : H.index = degree) :
    ∃ f : (G ⧸ H) → (A ⧸ H.map π), Function.Surjective f ∧
      (∀ g : G, f (g : G ⧸ H) = (π g : A ⧸ H.map π)) ∧
      (H.map π).index ≤ degree := by
  classical
  have reps : ∀ x : G ⧸ H, ∃ g : G, (g : G ⧸ H) = x :=
    fun x => QuotientGroup.mk_surjective x
  choose r hr using reps
  let f : (G ⧸ H) → (A ⧸ H.map π) := fun x => (π (r x) : A ⧸ H.map π)
  have hf : ∀ g : G, f (g : G ⧸ H) = (π g : A ⧸ H.map π) := by
    intro g
    unfold f
    apply QuotientGroup.eq.mpr
    exact ⟨(r (g : G ⧸ H))⁻¹ * g, QuotientGroup.eq.mp (hr (g : G ⧸ H)),
      by rw [map_mul, map_inv]⟩
  have hs : Function.Surjective f := by
    intro y
    obtain ⟨a, rfl⟩ := QuotientGroup.mk_surjective y
    obtain ⟨g, rfl⟩ := hπ a
    exact ⟨(g : G ⧸ H), hf g⟩
  refine ⟨f, hs, hf, ?_⟩
  rw [← hd, Subgroup.index_eq_card, Subgroup.index_eq_card]
  exact Nat.card_le_card_of_surjective f hs

end Q473.CE74.R2881B
