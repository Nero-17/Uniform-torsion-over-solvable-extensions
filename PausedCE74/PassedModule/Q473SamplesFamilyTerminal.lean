import Q473SamplesFamilyParsedPrefixes
import FiberStageAllPrefixes

namespace Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags
open CategoryTheory AlgebraicGeometry FiniteProof
variable {K : Type} [Field K] {a : Ranked K} {n : ℕ}

theorem Stage.family_terminal_reader (s : Stage a n) (h : s.Valid)
    (avoid : ∀ z : Spec (CommRingCat.of K) ⟶ a.family.powers.W n,
      z ≫ a.family.powers.q n ≫ a.family.t = 𝟙 _ →
        z (IsLocalRing.closedPoint K) ∉ s.V n)
    (verify : Option (Option (Fin n)) → Instruction (Option (Option (Fin n))) → ℕ → Bool)
    (safe : ∀ x u t, verify x u t = true → ∀ k, (s.actualLabels h x).family.occurs k →
      sampleCheck (fun j => (s.actualLabels h j).family.occurs) k u)
    (trees : ∀ i, ∃ d, Derives (readPlans (parseCode verify)) (some i, d))
    {b : Spec (CommRingCat.of K) ⟶ a.family.B} {k : ℕ}
    (points : Fin k ↪ a.family.points b) (hb : a.family.valid b) :
    (s.actualLabels h none).family.occurs k ∧
    k ≤ Finset.univ.sup (fun i =>
      (FiniteProof.bound (readPlans (parseCode verify)) (some i) (trees i)).val) ∧
    ∀ xs : List ℕ, xs.length = n → ¬ a.family.powers.good s.V points xs := by
  refine ⟨⟨b, hb, ⟨points⟩⟩,
    (s.family_actual_parsed_prefixes h avoid verify safe trees points hb).1, ?_⟩
  have top : ∀ j, j = n → ∀ z : Spec (CommRingCat.of K) ⟶ a.family.powers.W j,
      z ≫ a.family.powers.q j ≫ a.family.t = 𝟙 _ →
      z (IsLocalRing.closedPoint K) ∉ s.V j := by
    rintro _ rfl
    exact avoid
  rintro xs len ⟨hx, hit⟩
  exact top _ len (a.family.powers.tuple points xs hx).val
    (by rw [← Category.assoc, (a.family.powers.tuple points xs hx).property, hb.1]) hit

end Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags
