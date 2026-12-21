import FiberStageAllPrefixes
import SearchCode

namespace Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags
open CategoryTheory AlgebraicGeometry FiniteProof
variable {K : Type} [Field K] {a : Ranked K} {n : ℕ}

open scoped Classical
theorem Stage.samples_parsed_points_ordered (s : Stage a n) (h : s.Valid)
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
  have prefixes := s.allActualPrefixesAvoid h points hb avoid
    (fun i hi => (Nat.not_le_of_lt large) (child i m hi))
  have exc : (s.actualLabels h (some none)).family.occurs m := by
    letI := h.irrBase
    apply a.reducedBaseChildOccurs s.V a.d.pred h.hd h.dim
      (h.op 0 (Nat.zero_le n)).1 (h.op 0 (Nat.zero_le n)).2
    refine ⟨b, ⟨hb.1, hb.2, ?_⟩, ⟨points⟩⟩
    intro hit
    have empty : ¬ a.family.powers.good s.V points [] := prefixes [] (Nat.zero_le n)
    exact empty ⟨by simp, by rw [Payload.GeometricFamily.Tower.tuple]; exact hit⟩
  refine ⟨prefixes, ?_, exc, ?_⟩
  · intro i hi u
    exact prefixes (List.ofFn (fun j => (u j).val)) (by simpa using hi)
  · exact checkedPlans (parseCode verify) occ (parse_local verify occ safe)
      (tag none) (trees none) m (root none m exc)

end Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags
