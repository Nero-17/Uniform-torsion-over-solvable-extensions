import SearchLift19Tests

namespace Q473Plus.Effect.FiniteProof.Lift19
open Atlas Atlas.Query

theorem card21 {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] {p r : ℕ}
    (d : ℕ) (g : Query K (Fin r ⊕ Fin p))
    (h : ∀ x : Fin p → Ω, ¬ ∃ f : Fin (d+1) → (Fin r → Ω),
      Function.Injective f ∧ ∀ i, holds id g (Sum.elim (f i) x)) :
    holds id (fibreLeaf 1 g d) (Empty.elim : Empty → Ω) := by
  apply (fibreLeaf_spec id (1 : K) rfl g d).mpr
  rintro x z ⟨mem, inj⟩
  exact h x ⟨fun i j => z (i,j), inj, mem⟩

#print axioms card21
end Q473Plus.Effect.FiniteProof.Lift19
