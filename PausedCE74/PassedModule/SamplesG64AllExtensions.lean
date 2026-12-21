import FiberStageFullPool
import SamplesTreeCheckedRoot

namespace Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags
open CategoryTheory AlgebraicGeometry FiniteProof Atlas
open scoped Classical

theorem Stage.excludeShortOfAllExtensions {K : Type} [Field K] {a : Ranked K} {n : ℕ}
    (s : Stage a n) (h : s.Valid)
    {b : Spec (CommRingCat.of K) ⟶ a.family.B} {k : ℕ}
    (points : Fin k ↪ a.family.points b) (hb : a.family.valid b)
    (xs : List ℕ) (hi : xs.length < n)
    {R F Ω α : Type} [Field F] [Field Ω] [Algebra F Ω]
    [DecidableEq α] [Encodable α] {p r : ℕ}
    (c : R → F) {one : R} (ho : c one = 1) {solve : Query R Empty → Bool}
    (hs : ∀ q, solve q = true ↔ Atlas.Query.holds c q (Empty.elim : Empty → Ω))
    {chart : α → Query R (Fin r ⊕ Fin p)} {tag : α}
    (tree : SeedChartTree one solve chart tag)
    (root : (s.actualLabels h (some (some ⟨xs.length,hi⟩))).family.occurs k →
      chartOccurs c chart Ω tag k)
    (large : (FiniteProof.bound (readPlans (parseCode (chartCheck one solve chart)))
      tag tree.derives).val < k)
    (all : ∀ x : Fin k, ¬ a.family.powers.good s.V points (xs ++ [x.val]).reverse) :
    ¬ a.family.powers.good s.V points xs.reverse := by
  intro good
  obtain ⟨full, _, actual, _⟩ := s.fullBadPoolActual h points hb xs hi good
  have blocked : ∀ x : Fin k, ¬ a.family.powers.good s.V points (x.val :: xs.reverse) := by
    intro x
    simpa only [List.reverse_append, List.reverse_singleton, List.singleton_append] using all x
  exact (not_le_of_gt large) (tree.checkedRoot c ho hs k (root (actual (full.mpr blocked))))

#print axioms Stage.excludeShortOfAllExtensions
end Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags
