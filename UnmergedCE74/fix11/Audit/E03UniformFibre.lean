import D03FixedFibre

namespace Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags
open CategoryTheory AlgebraicGeometry FiniteProof
variable {K : Type} [Field K] {a : Ranked K} {n : ℕ}

theorem Stage.fixedFibre_uniform_bound (s : Stage a n) (h : s.Valid)
    (avoid : ∀ z : Spec (CommRingCat.of K) ⟶ a.family.powers.W n,
      z ≫ a.family.powers.q n ≫ a.family.t = 𝟙 _ →
        z (IsLocalRing.closedPoint K) ∉ s.V n)
    (verify : Option (Option (Fin n)) → Instruction (Option (Option (Fin n))) → ℕ → Bool)
    (safe : ∀ x u t, verify x u t = true → ∀ k, (s.actualLabels h x).family.occurs k →
      sampleCheck (fun j => (s.actualLabels h j).family.occurs) k u)
    (trees : ∀ i, ∃ d, Derives (readPlans (parseCode verify)) (some i, d))
    : ∃ M : ℕ, ∀ b : Spec (CommRingCat.of K) ⟶ a.family.B,
      a.family.valid b → Finite (a.family.points b) ∧ Nat.card (a.family.points b) ≤ M := by
  refine ⟨Finset.univ.sup (fun i =>
    (FiniteProof.bound (readPlans (parseCode verify)) (some i) (trees i)).val), ?_⟩
  intro b hb
  have result := s.fixedFibre_all_ordered_samples h avoid verify safe trees hb
  exact ⟨result.1, result.2.1⟩

end Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags
