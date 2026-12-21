import Q473StrataComponentAtlas65
import ComponentDim65

namespace Q473Plus.Effect.Payload.GeometricFamily.Ranked
open AlgebraicGeometry

theorem retainedTopAtlas68 (X : Scheme.{0}) (S : Finset (Set ↥X))
    (specs : ∀ C ∈ S, IsIrreducible C ∧ IsClosed C) (d : ℕ)
    (parent : topologicalKrullDim ↥X < d)
    (U : {C // C ∈ S} → Set ↥X)
    (op : ∀ i, IsOpen (U i)) (sub : ∀ i, U i ⊆ i.val)
    (hit : ∀ i : {C // C ∈ S}, ¬ topologicalKrullDim ↥i.val < d.pred → (U i).Nonempty) :
    ∃ W : Set ↥X, IsOpen W ∧ AtlasFiniteSet (X := X) W ∧
      (∀ x, x ∈ W ↔ ∃ i : {C // C ∈ S}, ¬ topologicalKrullDim ↥i.val < d.pred ∧ x ∈ U i) ∧
      ∀ C ∈ S, topologicalKrullDim ↥(Subtype.val ⁻¹' Wᶜ : Set ↥C) < d.pred := by
  classical
  let V (i : {C // C ∈ S}) : TopologicalSpace.Opens ↥X :=
    if topologicalKrullDim ↥i.val < d.pred then ⊥ else ⟨U i, op i⟩
  let W := ⋃ i, (V i : Set ↥X)
  have ow : IsOpen W := isOpen_iUnion (fun i => (V i).isOpen)
  have inside (i : {C // C ∈ S}) : (V i : Set ↥X) ⊆ i.val := by
    unfold V
    split
    · exact Set.empty_subset _
    · exact sub i
  have eq : W = {x : X | ∃ i, x ∈ V i ∧ x ∈ i.val} := by
    ext x
    constructor
    · intro hx
      obtain ⟨i,hi⟩ := Set.mem_iUnion.mp hx
      exact ⟨i,hi,inside i hi⟩
    · rintro ⟨i,hi,_⟩
      exact Set.mem_iUnion.mpr ⟨i,hi⟩
  refine ⟨W,ow,eq.symm ▸ componentAtlas65 X S specs V,?_,?_⟩
  · intro x
    rw [show x ∈ W ↔ ∃ i, x ∈ V i from Set.mem_iUnion] 
    constructor
    · rintro ⟨i,hi⟩
      unfold V at hi
      split at hi
      · exact False.elim hi
      · exact ⟨i,by assumption,hi⟩
    · rintro ⟨i,hi,hx⟩
      refine ⟨i,?_⟩
      unfold V
      rw [if_neg hi]
      change x ∈ U i
      exact hx
  · apply Q473.Strata.componentDim65 S W ow d parent
    · exact fun C hc => isIrreducible_iff_irreducibleSpace.mp (specs C hc).1
    · intro C hc
      by_cases h : topologicalKrullDim ↥C < d.pred
      · exact Or.inl h
      obtain ⟨x,hx⟩ := hit ⟨C,hc⟩ h
      refine Or.inr ⟨x,sub ⟨C,hc⟩ hx,Set.mem_iUnion.mpr ⟨⟨C,hc⟩,?_⟩⟩
      unfold V
      rw [if_neg h]
      change x ∈ U ⟨C,hc⟩
      exact hx

#print axioms retainedTopAtlas68
end Q473Plus.Effect.Payload.GeometricFamily.Ranked

