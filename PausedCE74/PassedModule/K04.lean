import Q473SamplesFamilyParsedPrefixes

namespace Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags
open FiniteProof Machine

theorem k04_checked_labels {α : Type} [DecidableEq α] [Encodable α] {n : ℕ}
    (verify : α → Instruction α → ℕ → Bool)
    (occ : α → ℕ → Prop)
    (safe : ∀ x u t, verify x u t = true → ∀ k, occ x k → sampleCheck occ k u)
    (tag : Option (Fin n) → α)
    (base : ∃ d, Derives (readPlans (parseCode verify)) (tag none, d))
    (fibre : ∀ j : Fin n, ∃ d, Derives (readPlans (parseCode verify)) (tag (some j), d)) :
    ∃ trees : ∀ i, ∃ d, Derives (readPlans (parseCode verify)) (tag i, d),
      ∀ i m, occ (tag i) m →
        m ≤ (FiniteProof.bound (readPlans (parseCode verify)) (tag i) (trees i)).val := by
  have trees : ∀ i, ∃ d, Derives (readPlans (parseCode verify)) (tag i, d) := by
    intro i
    cases i with
    | none => exact base
    | some j => exact fibre j
  refine ⟨trees, ?_⟩
  intro i m hit
  exact checkedPlans (parseCode verify) occ (parse_local verify occ safe)
    (tag i) (trees i) m hit

#print axioms k04_checked_labels
end Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags
