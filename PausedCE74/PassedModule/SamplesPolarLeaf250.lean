import SearchChart

namespace Q473Plus.Effect.FiniteProof
open Atlas Atlas.Query Machine
variable {K M Label : Type} [Field K] [Field M] [Algebra K M] {p r : ℕ}
  (solve : Query K Empty → Bool)
  (hs : ∀ q, solve q = true ↔ holds (id : K → K) q (Empty.elim : Empty → M))
  (chart : Label → Query K (Fin r ⊕ Fin p))

include hs in
theorem polarLeaf250 (x : Label) (d : ℕ)
    (bound : ∀ z : Fin p → M,
      let Y := {v : Fin r → M // holds (id : K → K) (chart x) (Sum.elim v z)}
      Finite Y ∧ Nat.card Y ≤ d) :
    chartCheck (1 : K) solve chart x (.leaf d) 0 = true := by
  exact fibreLeaf_complete (id : K → K) (1 : K) rfl solve hs (chart x) d bound

#print axioms polarLeaf250
end Q473Plus.Effect.FiniteProof
