import Q473SamplesFamilyParsedPrefixes

namespace Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags
open CategoryTheory AlgebraicGeometry FiniteProof
variable {K : Type} [Field K] {a : Ranked K} {n : ℕ}

theorem Stage.fixedFibre_all_ordered_samples (s : Stage a n) (h : s.Valid)
    (avoid : ∀ z : Spec (CommRingCat.of K) ⟶ a.family.powers.W n,
      z ≫ a.family.powers.q n ≫ a.family.t = 𝟙 _ →
        z (IsLocalRing.closedPoint K) ∉ s.V n)
    (verify : Option (Option (Fin n)) → Instruction (Option (Option (Fin n))) → ℕ → Bool)
    (safe : ∀ x u t, verify x u t = true → ∀ k, (s.actualLabels h x).family.occurs k →
      sampleCheck (fun j => (s.actualLabels h j).family.occurs) k u)
    (trees : ∀ i, ∃ d, Derives (readPlans (parseCode verify)) (some i, d))
    {b : Spec (CommRingCat.of K) ⟶ a.family.B} (hb : a.family.valid b) :
    Finite (a.family.points b) ∧
    Nat.card (a.family.points b) ≤ Finset.univ.sup (fun i =>
      (FiniteProof.bound (readPlans (parseCode verify)) (some i) (trees i)).val) ∧
    ((Finset.univ.sup (fun i : Fin n =>
      (FiniteProof.bound (readPlans (parseCode verify)) (some (some i)) (trees (some i))).val)) <
        Nat.card (a.family.points b) →
      ∃ e : Fin (Nat.card (a.family.points b)) ≃ a.family.points b,
        ∀ i ≤ n, ∀ u : Fin i → a.family.points b,
          ¬ a.family.powers.good s.V e.toEmbedding
            (List.ofFn (fun j => (e.symm (u j)).val)).reverse) := by
  classical
  letI : Finite (a.family.points b) := by
    by_contra hinf
    letI : Infinite (a.family.points b) := ⟨hinf⟩
    let bound := Finset.univ.sup (fun i =>
      (FiniteProof.bound (readPlans (parseCode verify)) (some i) (trees i)).val)
    let emb : Fin (bound + 1) ↪ a.family.points b :=
      ⟨fun j => Infinite.natEmbedding (a.family.points b) j.val,
        fun _ _ eq => Fin.ext ((Infinite.natEmbedding (a.family.points b)).injective eq)⟩
    exact Nat.not_succ_le_self bound (s.family_actual_parsed_prefixes h avoid verify safe trees emb hb).1
  let e := (Finite.equivFin (a.family.points b)).symm
  have H := s.family_actual_parsed_prefixes h avoid verify safe trees e.toEmbedding hb
  refine ⟨inferInstance, H.1, ?_⟩
  intro large
  refine ⟨e, ?_⟩
  intro i hi u
  apply H.2 large
  simpa using hi

end Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags
