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

theorem Stage.sampleActualLocalBound {K : Type} [Field K] {a : Ranked K} {n : ℕ}
    (s : Stage a n) (h : s.Valid)
    {b : Spec (CommRingCat.of K) ⟶ a.family.B} {k : ℕ}
    (points : Fin k ↪ a.family.points b) (hb : a.family.valid b)
    (xs : List ℕ) (hi : xs.length < n) (good : a.family.powers.good s.V points xs)
    (M : ℕ) (bound : ∀ m, (s.actualLabels h (some (some ⟨xs.length, hi⟩))).family.occurs m → m ≤ M)
    (blocked : ∀ x, x < k → ¬ a.family.powers.good s.V points (x :: xs)) :
    k ≤ M := by
  obtain ⟨bad, spec, occurs⟩ := s.sampleExtensionActual h points hb xs hi good
  obtain ⟨hxs, _⟩ := good
  have sub : Finset.range k ⊆ bad := by
    intro x hx
    have lt := Finset.mem_range.mp hx
    have ext : ∀ y ∈ x :: xs, y < k := by
      intro y hy
      rcases List.mem_cons.mp hy with rfl | hy
      · exact lt
      · exact hxs y hy
    exact (spec x).mpr ⟨ext, fun hit => blocked x lt ⟨ext, hit⟩⟩
  simpa only [Finset.card_range] using (Finset.card_le_card sub).trans (bound _ occurs)

end Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags

