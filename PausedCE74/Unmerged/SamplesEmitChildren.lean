import SearchDerived

namespace Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags
open CategoryTheory AlgebraicGeometry FiniteProof Machine
variable {K : Type} [Field K] {a : Ranked K} {n : ℕ}

theorem Stage.samples_emit_children (s : Stage a n) (h : s.Valid)
    (avoid : ∀ z : Spec (CommRingCat.of K) ⟶ a.family.powers.W n,
      z ≫ a.family.powers.q n ≫ a.family.t = 𝟙 _ →
        z (IsLocalRing.closedPoint K) ∉ s.V n)
    {α : Type} [DecidableEq α] [Encodable α]
    (verify : α → Instruction α → ℕ → Bool)
    (occ : α → ℕ → Prop)
    (safe : ∀ x u t, verify x u t = true → ∀ k, occ x k → sampleCheck occ k u)
    (tag : Option (Fin n) → α)
    (root : ∀ i k, (s.actualLabels h (some i)).family.occurs k → occ (tag i) k)
    (u : Option (Fin n) → Instruction α) (t : Option (Fin n) → ℕ)
    (yes : ∀ i, verify (tag i) (u i) (t i) = true)
    (below : ∀ i y, y ∈ (plans (u i)).flatMap support →
      ∃ d, Derives (readPlans (parseCode verify)) (y,d)) :
    ∃ trees : ∀ i, ∃ d, Derives (readPlans (parseCode verify)) (tag i,d),
      ∀ m, a.family.occurs m →
        m ≤ Finset.univ.sup (fun i =>
          (FiniteProof.bound (readPlans (parseCode verify)) (tag i) (trees i)).val) := by
  have trees := fun i => emit_code verify (tag i) (u i) (t i) (yes i) (below i)
  exact ⟨trees, s.samples_search_parsed h avoid verify occ safe tag root trees⟩

#print axioms Stage.samples_emit_children
end Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags
