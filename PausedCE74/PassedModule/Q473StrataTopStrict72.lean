import Q473StrataTopClosed68

namespace Q473Plus.Effect.Payload.GeometricFamily.Ranked
open AlgebraicGeometry Topology

theorem retainedTopStrict72 (X : Scheme.{0}) (S : Finset (Set ↥X))
    (specs : ∀ C ∈ S, IsIrreducible C ∧ IsClosed C)
    (cover : ∀ x : X, ∃ C ∈ S, x ∈ C) (n : ℕ)
    (dim : topologicalKrullDim ↥X = n)
    (U : {C // C ∈ S} → Set ↥X)
    (op : ∀ i, IsOpen (U i)) (sub : ∀ i, U i ⊆ i.val)
    (hit : ∀ i : {C // C ∈ S}, ¬ topologicalKrullDim ↥i.val < n → (U i).Nonempty) :
    ∃ W : Set ↥X, IsOpen W ∧ AtlasFiniteSet (X := X) W ∧
      (∀ x, x ∈ W ↔ ∃ i : {C // C ∈ S}, ¬ topologicalKrullDim ↥i.val < n ∧ x ∈ U i) ∧
      IsClosed Wᶜ ∧ topologicalKrullDim ↥(Wᶜ : Set ↥X) < topologicalKrullDim ↥X ∧
      ∀ (Y : Type) [TopologicalSpace Y] (j : Y → ↥(Wᶜ : Set ↥X)), IsInducing j →
        topologicalKrullDim Y < topologicalKrullDim ↥X := by
  have bound : topologicalKrullDim ↥X < (↑(n + 1 : ℕ) : WithBot ℕ∞) := by
    rw [dim]
    exact_mod_cast Nat.lt_succ_self n
  obtain ⟨W,ho,atlas,mem,hc,small⟩ :=
    retainedTopClosed68 X S specs cover (n + 1) bound U op sub hit
  have drop : topologicalKrullDim ↥(Wᶜ : Set ↥X) < topologicalKrullDim ↥X := by
    rw [dim]
    exact small
  exact ⟨W,ho,atlas,mem,hc,drop,fun _ _ _ hj => lt_of_le_of_lt hj.topologicalKrullDim_le drop⟩

end Q473Plus.Effect.Payload.GeometricFamily.Ranked
