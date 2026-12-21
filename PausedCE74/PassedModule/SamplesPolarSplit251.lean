import SearchChart

namespace Q473Plus.Effect.FiniteProof
open Atlas Atlas.Query Machine
variable {K M Label : Type} [Field K] [Field M] [Algebra K M] {p r : ℕ}
  (solve : Query K Empty → Bool)
  (hs : ∀ q, solve q = true ↔ holds (id : K → K) q (Empty.elim : Empty → M))
  (chart : Label → Query K (Fin r ⊕ Fin p))

include hs in
theorem polarSplit251 (x l u : Label)
    (cov : ∀ z : Fin p → M, ∀ v : Fin r → M,
      holds (id : K → K) (chart x) (Sum.elim v z) →
      holds (id : K → K) (chart l) (Sum.elim v z) ∨
      holds (id : K → K) (chart u) (Sum.elim v z)) :
    chartCheck (1 : K) solve chart x (.split l u) 0 = true := by
  change solve (splitQuery (1 : K) (chart x) (chart l) (chart u)) = true
  exact (hs _).mpr ((splitQuery_spec (id : K → K) (1 : K) rfl
    (chart x) (chart l) (chart u)).mpr cov)

#print axioms polarSplit251
end Q473Plus.Effect.FiniteProof
