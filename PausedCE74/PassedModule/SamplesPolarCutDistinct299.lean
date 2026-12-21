import SamplesPolarCutSupport297
import SearchRootOccurs

namespace Q473Plus.Effect.Degree
open CategoryTheory AlgebraicGeometry Payload Payload.GeometricFamily
open Q473Plus.Effect.FiniteProof.Extend19

set_option maxHeartbeats 4000000 in
theorem polarCutDistinct299 {K J : Type} [Field K] [Finite J]
    (E : List (MvPolynomial J K)) (d : ℕ)
    (b : Spec (CommRingCat.of K) ⟶ (cutFamily {p | p ∈ E} d).B)
    (hb : (cutFamily {p | p ∈ E} d).valid b) :
    ∃ a : Fin d → K, ∀ (l : ℕ) (v : Fin l → (cutFamily {p | p ∈ E} d).points b),
      ∃ s : Finset (J × Fin d → K), s.card = Nat.card (Set.range v) ∧
        ∀ x ∈ s, satisfies (rootEquations E d) [separableOpen K J d] (Sum.elim a x) := by
  classical
  obtain ⟨a, e, he⟩ := polarCutSupport297 {p | p ∈ E} d b hb
  refine ⟨a, ?_⟩
  intro l v
  let w := fun i => (e (v i)).val
  letI := (Set.finite_range w).fintype
  let incl : Set.range w ↪ (J × Fin d → K) := ⟨Subtype.val, Subtype.val_injective⟩
  refine ⟨Finset.univ.map incl, ?_, ?_⟩
  · rw [Finset.card_map, Finset.card_univ, (he l v).2]
    exact (Nat.card_eq_fintype_card (α := Set.range w)).symm
  · intro x hx
    obtain ⟨u, _, rfl⟩ := Finset.mem_map.mp hx
    obtain ⟨i, hi⟩ := u.property
    change satisfies _ _ (Sum.elim a u.val)
    rw [← hi]
    exact rootEquations_satisfies E d a _ (e (v i)).property

#print axioms polarCutDistinct299
end Q473Plus.Effect.Degree
