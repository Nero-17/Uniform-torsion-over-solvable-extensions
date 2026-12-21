import SamplesEmptyPrefixActualBase
import SearchCode

namespace Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags
open CategoryTheory AlgebraicGeometry FiniteProof
open scoped Classical

theorem Stage.t04_bad_empty_max {K : Type} [Field K] {a : Ranked K} {n m : ℕ}
    (s : Stage a n) (h : s.Valid)
    {b : Spec (CommRingCat.of K) ⟶ a.family.B} (hb : a.family.valid b)
    (points : Fin m ↪ a.family.points b)
    (bad : ¬ a.family.powers.good s.V points [])
    (bound : Option (Fin n) → ℕ)
    (checked : ∀ d, (s.actualLabels h (some none)).family.occurs d → d ≤ bound none) :
    (a.family.powers.basePart s.V).valid b ∧
    (s.actualLabels h (some none)).family.occurs m ∧
    (∃ base, (s.actualLabels h (some none)).family.valid base ∧
      Nonempty (Fin m ↪ (s.actualLabels h (some none)).family.points base)) ∧
    m ≤ bound none ∧
    m ≤ max (bound none) (Finset.univ.sup fun i : Fin n => bound (some i)) ∧
    m ≤ Finset.univ.sup bound := by
  obtain ⟨valid, occurs⟩ := s.emptyPrefix_actualBase h hb points bad
  have le := checked m occurs
  refine ⟨valid, occurs, ?_, le, le.trans (le_max_left _ _),
    le.trans (Finset.le_sup (f := bound) (Finset.mem_univ none))⟩
  obtain ⟨base, ok, emb⟩ := occurs
  exact ⟨base, ok, emb⟩

#print axioms Stage.t04_bad_empty_max
end Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags
