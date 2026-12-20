import Q473SamplesParsedPointsOrdered
import Q473SamplesRepeatedReindex
import SearchCode

namespace Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags
open CategoryTheory AlgebraicGeometry FiniteProof
variable {K : Type} [Field K] {a : Ranked K} {n : ℕ}

open scoped Classical
theorem Stage.samples_parsed_reindex (s : Stage a n) (h : s.Valid)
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
    (∀ (i : ℕ), i ≤ n → ∀ x : Fin m,
      ¬ a.family.powers.good s.V points (List.replicate i x.val)) ∧
    (∀ (r i : ℕ), i ≤ n → ∀ (u : Fin r → Fin m) (f : Fin i → Fin r),
      ¬ a.family.powers.good s.V points
        (List.ofFn (fun j => (u (f j)).val)).reverse) ∧
    (∀ (r i : ℕ), i ≤ n → ∀ (u : Fin r → ↥(Finset.range m)) (f : Fin i → Fin r),
      ¬ a.family.powers.good s.V points
        (List.ofFn (fun j => (u (f j)).val)).reverse) ∧
    (¬ a.family.powers.good s.V points []) ∧
    (s.actualLabels h (some none)).family.occurs m ∧
    m ≤ (FiniteProof.bound (readPlans (parseCode verify)) (tag none) (trees none)).val := by
  have child (i : Fin n) (k : ℕ)
      (hk : (s.actualLabels h (some (some i))).family.occurs k) :
      k ≤ Finset.univ.sup (fun j : Fin n =>
        (FiniteProof.bound (readPlans (parseCode verify)) (tag (some j)) (trees (some j))).val) := by
    exact (checkedPlans (parseCode verify) occ (parse_local verify occ safe) (tag (some i)) (trees (some i)) k
      (root (some i) k hk)).trans
        (Finset.le_sup (f := fun j : Fin n =>
          (FiniteProof.bound (readPlans (parseCode verify)) (tag (some j)) (trees (some j))).val) (Finset.mem_univ i))
  obtain ⟨prefixes, _, exc, baseBound⟩ :=
    s.samples_parsed_points_ordered h avoid verify occ safe tag root trees points hb large
  obtain ⟨rep, reindex, rangeReindex⟩ :=
    s.actualRepeatedReindexAvoid h points hb avoid
      (fun i hi => (Nat.not_le_of_lt large) (child i m hi))
  exact ⟨rep, reindex, rangeReindex, prefixes [] (Nat.zero_le n), exc, baseBound⟩

end Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags
