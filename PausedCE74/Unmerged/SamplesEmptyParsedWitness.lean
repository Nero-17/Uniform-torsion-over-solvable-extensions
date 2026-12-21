import SamplesEmptyParsed
import SearchProjection

namespace Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags
open CategoryTheory AlgebraicGeometry FiniteProof Atlas Atlas.Query

theorem Stage.samplesEmptyParsedWitness {K : Type} [Field K] [CharZero K] {a : Ranked K}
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
    (tree : ∃ d, Derives (readPlans (parseCode verify)) (tag, d))

    (m : ℕ) (hm : a.family.occurs m) :
    ∃ (pool : Finset ℕ) (op : List ℕ → Prop),
      m = pool.card ∧ ¬ op [] ∧
      (pool = ∅ ↔ m = 0) ∧
      (∀ i : Option (Fin 0), i = none) ∧
      (s.actualLabels h (some none)).family.occurs pool.card ∧
      occ tag pool.card ∧
      pool.card ≤ (FiniteProof.bound (readPlans (parseCode verify)) tag tree).val := by
  have avoid := sample_avoid_normalized a.family 0 (s.V 0) graph target exception
    cover encode off
  obtain ⟨pool, op, size, exceptional, _, top⟩ :=
    projection_sample (fun y => (s.labels h y).family) none (some none) [] s.V
      rfl (by intro i hi; exact (Nat.not_lt_zero i hi).elim) avoid m hm
  have emptyPrefix : ¬ op [] := top [] rfl (by simp)
  have baseHit : (a.family.powers.basePart s.V).occurs pool.card :=
    exceptional emptyPrefix
  letI := h.irrBase
  have actual : (s.actualLabels h (some none)).family.occurs pool.card :=
    a.reducedBaseChildOccurs s.V a.d.pred h.hd h.dim
      (h.op 0 (Nat.zero_le 0)).1 (h.op 0 (Nat.zero_le 0)).2 pool.card baseHit
  have hit := root pool.card actual
  refine ⟨pool, op, size, emptyPrefix, ?_, ?_, actual, hit,
    checkedPlans (parseCode verify) occ (parse_local verify occ safe) tag tree _ hit⟩
  · rw [size, Finset.card_eq_zero]
  · intro i
    cases i with
    | none => rfl
    | some j => exact Fin.elim0 j

#print axioms Stage.samplesEmptyParsedWitness
end Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags
