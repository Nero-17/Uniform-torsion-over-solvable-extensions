import Q473SamplesParsedPointsOrdered
import SamplesEmptyPrefixActualBase
import SearchCode

namespace Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags
open CategoryTheory AlgebraicGeometry FiniteProof
variable {K : Type} [Field K] {a : Ranked K} {n : ℕ}

open scoped Classical
theorem Stage.samples_parsed_points_base (s : Stage a n) (h : s.Valid)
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
    (∀ xs : List ℕ, xs.length ≤ n → ¬ a.family.powers.good s.V points xs.reverse) ∧
    (∀ i ≤ n, ∀ u : Fin i → Fin m,
      ¬ a.family.powers.good s.V points (List.ofFn (fun j => (u j).val)).reverse) ∧
    (a.family.powers.basePart s.V).valid b ∧
    (s.actualLabels h (some none)).family.occurs m ∧
    m ≤ (FiniteProof.bound (readPlans (parseCode verify)) (tag none) (trees none)).val := by
  obtain ⟨prefixes, tuples, _, treeBound⟩ :=
    s.samples_parsed_points_ordered h avoid verify occ safe tag root trees points hb large
  have empty : ¬ a.family.powers.good s.V points [] := prefixes [] (Nat.zero_le n)
  obtain ⟨valid, actual⟩ := s.emptyPrefix_actualBase h hb points empty
  exact ⟨prefixes, tuples, valid, actual, treeBound⟩

theorem Stage.emptyBase_no_emptyPrefix (s : Stage a n) (h : s.Valid)
    {b : Spec (CommRingCat.of K) ⟶ a.family.B} (hb : a.family.valid b)
    {m : ℕ} (points : Fin m ↪ a.family.points b)
    (empty : (a.family.powers.basePart s.V).base = ∅) :
    a.family.powers.good s.V points [] := by
  by_contra bad
  have valid := (s.emptyPrefix_actualBase h hb points bad).1
  have mem : b (IsLocalRing.closedPoint K) ∈ (a.family.powers.basePart s.V).base := valid.2
  rw [empty] at mem
  exact mem

#print axioms Stage.samples_parsed_points_base
#print axioms Stage.emptyBase_no_emptyPrefix
end Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags
