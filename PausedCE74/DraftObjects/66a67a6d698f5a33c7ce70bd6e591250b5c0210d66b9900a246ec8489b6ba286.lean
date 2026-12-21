import SamplesFiberOccurs
import SearchRealized

namespace Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags
open CategoryTheory AlgebraicGeometry FiniteProof

theorem Stage.sampleExtensionActual {K : Type} [Field K] {a : Ranked K} {n : ℕ}
    (s : Stage a n) (h : s.Valid)
    {b : Spec (CommRingCat.of K) ⟶ a.family.B} {k : ℕ}
    (points : Fin k ↪ a.family.points b) (hb : a.family.valid b)
    (xs : List ℕ) (hi : xs.length < n) (good : a.family.powers.good s.V points xs) :
    ∃ bad : Finset ℕ, (∀ x, x ∈ bad ↔ ∃ e : ∀ y ∈ x :: xs, y < k,
      (a.family.powers.tuple points (x :: xs) e).val (IsLocalRing.closedPoint K) ∉
        s.V (xs.length + 1)) ∧
      (s.actualLabels h (some (some ⟨xs.length, hi⟩))).family.occurs bad.card := by
  obtain ⟨bad, exactBad, occurs⟩ :=
    a.family.powers.sample_extension_fibre_occurs s.V points hb xs good
  refine ⟨bad, exactBad, ?_⟩
  exact actualSmaller_occurs (s.branch h (some ⟨xs.length, hi⟩))
    (h.op xs.length hi.le).1 (h.op _ hi).1.isClosed_compl bad.card occurs

end Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags
