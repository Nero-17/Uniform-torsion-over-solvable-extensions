import SearchDerived

namespace Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags
open CategoryTheory AlgebraicGeometry FiniteProof
variable {K : Type} [Field K] {a : Ranked K} {n : ℕ}

theorem Stage.family_actual_derived (s : Stage a n) (h : s.Valid)
    (avoid : ∀ z : Spec (CommRingCat.of K) ⟶ a.family.powers.W n,
      z ≫ a.family.powers.q n ≫ a.family.t = 𝟙 _ →
        z (IsLocalRing.closedPoint K) ∉ s.V n)
    (read : ℕ → Option (FiniteProof.Rule (Option (Option (Fin n)))))
    (sound : ∀ i r, read i = some r →
      (∀ p ∈ r.premises, ∀ k, (s.actualLabels h p.1).family.occurs k → k ≤ p.2) →
      ∀ k, (s.actualLabels h r.result.1).family.occurs k → k ≤ r.result.2)
    (trees : ∀ i, ∃ d, Derives read (some i, d))
    (m : ℕ) (hm : a.family.occurs m) :
    m ≤ Finset.univ.sup (fun i => (FiniteProof.bound read (some i) (trees i)).val) := by
  exact s.samples_search_derived h avoid read (fun j => (s.actualLabels h j).family.occurs)
    sound some (fun _ _ hk => hk) trees m hm

theorem Stage.family_actual_parsed (s : Stage a n) (h : s.Valid)
    (avoid : ∀ z : Spec (CommRingCat.of K) ⟶ a.family.powers.W n,
      z ≫ a.family.powers.q n ≫ a.family.t = 𝟙 _ →
        z (IsLocalRing.closedPoint K) ∉ s.V n)
    (verify : Option (Option (Fin n)) → Instruction (Option (Option (Fin n))) → ℕ → Bool)
    (safe : ∀ x u t, verify x u t = true → ∀ k, (s.actualLabels h x).family.occurs k →
      sampleCheck (fun j => (s.actualLabels h j).family.occurs) k u)
    (trees : ∀ i, ∃ d, Derives (readPlans (parseCode verify)) (some i, d))
    (m : ℕ) (hm : a.family.occurs m) :
    m ≤ Finset.univ.sup (fun i =>
      (FiniteProof.bound (readPlans (parseCode verify)) (some i) (trees i)).val) := by
  exact s.samples_search_parsed h avoid verify (fun j => (s.actualLabels h j).family.occurs)
    safe some (fun _ _ hk => hk) trees m hm

end Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags
