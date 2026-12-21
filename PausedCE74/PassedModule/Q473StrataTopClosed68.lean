import Q473StrataTopAtlas68
import ComponentClosedDim65

namespace Q473Plus.Effect.Payload.GeometricFamily.Ranked
open AlgebraicGeometry

theorem retainedTopClosed68 (X : Scheme.{0}) (S : Finset (Set ↥X))
    (specs : ∀ C ∈ S, IsIrreducible C ∧ IsClosed C)
    (cover : ∀ x : X, ∃ C ∈ S, x ∈ C) (d : ℕ)
    (parent : topologicalKrullDim ↥X < d)
    (U : {C // C ∈ S} → Set ↥X)
    (op : ∀ i, IsOpen (U i)) (sub : ∀ i, U i ⊆ i.val)
    (hit : ∀ i : {C // C ∈ S}, ¬ topologicalKrullDim ↥i.val < d.pred → (U i).Nonempty) :
    ∃ W : Set ↥X, IsOpen W ∧ AtlasFiniteSet (X := X) W ∧
      (∀ x, x ∈ W ↔ ∃ i : {C // C ∈ S}, ¬ topologicalKrullDim ↥i.val < d.pred ∧ x ∈ U i) ∧
      IsClosed Wᶜ ∧ topologicalKrullDim ↥(Wᶜ : Set ↥X) < d.pred := by
  obtain ⟨W,ho,atlas,mem,pieces⟩ := retainedTopAtlas68 X S specs d parent U op sub hit
  exact ⟨W,ho,atlas,mem,ho.isClosed_compl,
    Q473.Strata.finiteClosedCoverDim65 S W d.pred (fun C hc => (specs C hc).2) cover pieces⟩

end Q473Plus.Effect.Payload.GeometricFamily.Ranked
