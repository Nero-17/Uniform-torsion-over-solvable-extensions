import EmptyStage
import SearchCode

namespace Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags
open CategoryTheory AlgebraicGeometry FiniteProof Atlas Atlas.Query

theorem Stage.samplesEmptyParsed {K : Type} [Field K] [CharZero K] {a : Ranked K}
    (s : Stage a 0) (h : s.Valid)
    {r p : ℕ} (graph : Query K (Fin r ⊕ Fin p))
    (target exception : Set (Fin r → AlgebraicClosure K))
    (cover : ∀ w : Fin r → K, algebraMap K (AlgebraicClosure K) ∘ w ∈ target →
      algebraMap K (AlgebraicClosure K) ∘ w ∈ exception)
    (encode : ∀ z : Spec (CommRingCat.of K) ⟶ a.family.powers.W 0,
      z ≫ a.family.powers.q 0 ≫ a.family.t = 𝟙 _ →
      z (IsLocalRing.closedPoint K) ∈ s.V 0 →
      ∃ x : Fin p → K, ∃! y : Fin r → AlgebraicClosure K,
        Atlas.Query.holds id graph (Sum.elim y (algebraMap K (AlgebraicClosure K) ∘ x)))
    (off : ∀ (x : Fin p → K) (y : Fin r → AlgebraicClosure K),
      Atlas.Query.holds id graph (Sum.elim y (algebraMap K (AlgebraicClosure K) ∘ x)) →
      y ∈ target ∧ y ∉ exception)

    {α : Type} [DecidableEq α] [Encodable α]
    (verify : α → Instruction α → ℕ → Bool)
    (occ : α → ℕ → Prop)
    (safe : ∀ x u t, verify x u t = true → ∀ k, occ x k → sampleCheck occ k u)
    (tag : α)
    (root : ∀ k, (s.actualLabels h (some none)).family.occurs k → occ tag k)
    (tree : ∃ d, Derives (readPlans (parseCode verify)) (tag, d)) :
    ∀ m, a.family.occurs m →
      m ≤ (FiniteProof.bound (readPlans (parseCode verify)) tag tree).val := by
  apply s.samplesEmptyStage h graph target exception cover encode off
    (FiniteProof.bound (readPlans (parseCode verify)) tag tree).val
  intro k hk
  exact checkedPlans (parseCode verify) occ (parse_local verify occ safe) tag tree k (root k hk)

#print axioms Stage.samplesEmptyParsed
end Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags

