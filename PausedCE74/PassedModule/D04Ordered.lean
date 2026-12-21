import Q473SamplesFamilyParsedPrefixes

namespace Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags
open CategoryTheory AlgebraicGeometry FiniteProof
variable {K : Type} [Field K] {a : Ranked K} {n : ℕ}

theorem Stage.d04_ordered_prefixes (s : Stage a n) (h : s.Valid)
    (avoid : ∀ z : Spec (CommRingCat.of K) ⟶ a.family.powers.W n,
      z ≫ a.family.powers.q n ≫ a.family.t = 𝟙 _ →
        z (IsLocalRing.closedPoint K) ∉ s.V n)
    (verify : Option (Option (Fin n)) → Instruction (Option (Option (Fin n))) → ℕ → Bool)
    (safe : ∀ x u t, verify x u t = true → ∀ k, (s.actualLabels h x).family.occurs k →
      sampleCheck (fun j => (s.actualLabels h j).family.occurs) k u)
    (trees : ∀ i, ∃ d, Derives (readPlans (parseCode verify)) (some i, d))
    {b : Spec (CommRingCat.of K) ⟶ a.family.B} {k : ℕ}
    (points : Fin k ↪ a.family.points b) (hb : a.family.valid b) :
    k ≤ Finset.univ.sup (fun i =>
      (FiniteProof.bound (readPlans (parseCode verify)) (some i) (trees i)).val) ∧
    ((Finset.univ.sup (fun i : Fin n =>
      (FiniteProof.bound (readPlans (parseCode verify)) (some (some i)) (trees (some i))).val)) < k →
      ∀ xs : List (Fin k), ∀ j : ℕ, j ≤ n →
        ¬ a.family.powers.good s.V points ((xs.take j).map Fin.val).reverse) := by
  obtain ⟨bound, prefixes⟩ :=
    s.family_actual_parsed_prefixes h avoid verify safe trees points hb
  refine ⟨bound, ?_⟩
  intro large xs j hj
  apply prefixes large
  rw [List.length_map, List.length_take]
  exact (min_le_left _ _).trans hj

end Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags
