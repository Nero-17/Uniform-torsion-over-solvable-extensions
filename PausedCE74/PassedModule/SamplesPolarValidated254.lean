import SamplesPolarLeaf250
import SamplesPolarSplit251
import SamplesPolarChildren252

namespace Q473Plus.Effect.FiniteProof
open Atlas Atlas.Query Machine

theorem polarValidated254 {K M Label β : Type} [Field K] [Field M] [Algebra K M] {p r : ℕ}
    (solve : Query K Empty → Bool)
    (hs : ∀ q, solve q = true ↔ holds (id : K → K) q (Empty.elim : Empty → M))
    (chart : Label → Query K (Fin r ⊕ Fin p))
    (label : β → Label) (branch : β → ℕ ⊕ (β × β))
    (leaf : ∀ x d, branch x = .inl d → ∀ z : Fin p → M,
      let Y := {v : Fin r → M // holds (id : K → K) (chart (label x)) (Sum.elim v z)}
      Finite Y ∧ Nat.card Y ≤ d)
    (split : ∀ x l u, branch x = .inr (l,u) → ∀ z : Fin p → M, ∀ v : Fin r → M,
      holds (id : K → K) (chart (label x)) (Sum.elim v z) →
      holds (id : K → K) (chart (label l)) (Sum.elim v z) ∨
      holds (id : K → K) (chart (label u)) (Sum.elim v z)) :
    ∀ x, chartCheck (1 : K) solve chart (label x) (polarInstruction252 label branch x) 0 = true := by
  intro x
  cases h : branch x with
  | inl d =>
    simpa only [polarInstruction252,h] using polarLeaf250 solve hs chart (label x) d (leaf x d h)
  | inr lr =>
    rcases lr with ⟨l,u⟩
    simpa only [polarInstruction252,h] using
      polarSplit251 solve hs chart (label x) (label l) (label u) (split x l u h)

#print axioms polarValidated254
end Q473Plus.Effect.FiniteProof
