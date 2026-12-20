import HilbertGreedyExpansion

namespace Q473Plus.Effect.Payload.HilbertBoundedCode

theorem cut_of_generators {L X J G : Type} [Field L] [Fintype J]
    (v : J → X → L) (f : G → X → L) (S : Set X)
    (zero : ∀ x, x ∈ S ↔ ∀ g, f g x = 0)
    (span : ∀ g, f g ∈ Submodule.span L (Set.range v)) :
    ∀ x, x ∉ S → ∃ c : J → L, (∀ y ∈ S, ∑ i, c i * v i y = 0) ∧
      ∑ i, c i * v i x ≠ 0 := by
  intro x hx
  have h : ¬ ∀ g, f g x = 0 := fun h => hx ((zero x).mpr h)
  obtain ⟨g,hg⟩ := not_forall.mp h
  obtain ⟨c,hc⟩ := greedy_expansion v (f g) (span g)
  refine ⟨c, fun y hy => (hc y).symm.trans ((zero y).mp hy g), ?_⟩
  exact fun he => hg ((hc x).trans he)

#print axioms cut_of_generators
end Q473Plus.Effect.Payload.HilbertBoundedCode
