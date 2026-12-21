import Q473SamplesParsedPointsOrdered
import SamplesEmptyPrefixActualBase
import SearchCode

namespace Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags
open CategoryTheory AlgebraicGeometry FiniteProof
variable {K : Type} [Field K] {a : Ranked K} {n : ℕ}

open scoped Classical
theorem Stage.fixedBaseParse25 (s : Stage a n) (h : s.Valid)
    (avoid : ∀ z : Spec (CommRingCat.of K) ⟶ a.family.powers.W n,
      z ≫ a.family.powers.q n ≫ a.family.t = 𝟙 _ →
        z (IsLocalRing.closedPoint K) ∉ s.V n)
    {α : Type} [DecidableEq α] [Encodable α]
    (verify : α → Instruction α → ℕ → Bool)
    (occ : α → ℕ → Prop)
    (safe : ∀ x u t, verify x u t = true → ∀ k, occ x k → sampleCheck occ k u)
    (tag : Option (Fin n) → α)
    (root : ∀ i k, (s.actualLabels h (some i)).family.occurs k → occ (tag i) k)
    (trees : ∀ i, ∃ d, Derives (readPlans (parseCode verify)) (tag i, d))
    {b : Spec (CommRingCat.of K) ⟶ a.family.B} {m : ℕ}
    (points : Fin m ↪ a.family.points b) (hb : a.family.valid b)
    (large : (Finset.univ.sup (fun i : Fin n =>
      (FiniteProof.bound (readPlans (parseCode verify)) (tag (some i)) (trees (some i))).val)) < m) :
    (a.family.powers.basePart s.V).valid b ∧
    ∀ k, ∀ q : Fin k ↪ a.family.points b,
      (¬ a.family.powers.good s.V q []) ∧
      (s.actualLabels h (some none)).family.occurs k ∧
      k ≤ (FiniteProof.bound (readPlans (parseCode verify)) (tag none) (trees none)).val := by
  have bad : ¬ a.family.powers.good s.V points [] :=
    (s.samples_parsed_points_ordered h avoid verify occ safe tag root trees points hb large).1
      [] (Nat.zero_le n)
  have vb := (s.emptyPrefix_actualBase h hb points bad).1
  refine ⟨vb, ?_⟩
  intro k q
  have failed : ¬ a.family.powers.good s.V q [] := by
    rintro ⟨hq, hit⟩
    rw [Payload.GeometricFamily.Tower.tuple] at hit
    exact vb.2.2 hit
  have actual := (s.emptyPrefix_actualBase h hb q failed).2
  exact ⟨failed, actual, checkedPlans (parseCode verify) occ (parse_local verify occ safe)
    (tag none) (trees none) k (root none k actual)⟩

#print axioms Stage.fixedBaseParse25
end Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags
