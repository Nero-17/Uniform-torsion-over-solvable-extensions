import SamplesZeroPoints
import Q473SamplesParsedPointsOrdered

namespace Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags
open CategoryTheory AlgebraicGeometry FiniteProof
variable {K : Type} [Field K] {a : Ranked K}

theorem Stage.zero_parsed_points_ordered (s : Stage a 0) (h : s.Valid)
    (avoid : ∀ z : Spec (CommRingCat.of K) ⟶ a.family.powers.W 0,
      z ≫ a.family.powers.q 0 ≫ a.family.t = 𝟙 _ →
        z (IsLocalRing.closedPoint K) ∉ s.V 0)
    {α : Type} [DecidableEq α] [Encodable α]
    (verify : α → Instruction α → ℕ → Bool)
    (occ : α → ℕ → Prop)
    (safe : ∀ x u t, verify x u t = true → ∀ k, occ x k → sampleCheck occ k u)
    (tag : Option (Fin 0) → α)
    (root : ∀ k, (s.actualLabels h (some none)).family.occurs k → occ (tag none) k)
    (tree : ∃ d, Derives (readPlans (parseCode verify)) (tag none, d))
    {b : Spec (CommRingCat.of K) ⟶ a.family.B} {m : ℕ}
    (points : Fin m ↪ a.family.points b) (hb : a.family.valid b) :
    (∀ xs : List ℕ, xs.length ≤ 0 → ¬ a.family.powers.good s.V points xs.reverse) ∧
    (∀ i ≤ 0, ∀ u : Fin i → Fin m,
      ¬ a.family.powers.good s.V points (List.ofFn (fun j => (u j).val)).reverse) ∧
    (a.family.powers.basePart s.V).valid b ∧
    (s.actualLabels h (some none)).family.occurs m ∧
    occ (tag none) m ∧
    m ≤ (FiniteProof.bound (readPlans (parseCode verify)) (tag none) tree).val := by
  obtain ⟨bad, valid, actual⟩ := s.zero_points_base h avoid hb points
  have hit := root m actual
  have prefixes : ∀ xs : List ℕ, xs.length ≤ 0 →
      ¬ a.family.powers.good s.V points xs.reverse := by
    intro xs hx
    cases xs with
    | nil => exact bad
    | cons x xs => simp at hx
  refine ⟨prefixes, ?_, valid, actual, hit,
    checkedPlans (parseCode verify) occ (parse_local verify occ safe) (tag none) tree m hit⟩
  intro i hi u
  exact prefixes _ (by simpa only [List.length_ofFn] using hi)

#print axioms Stage.zero_parsed_points_ordered
end Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags
