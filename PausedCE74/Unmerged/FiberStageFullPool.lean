import FiberStageAppend

namespace Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags
open CategoryTheory AlgebraicGeometry FiniteProof
open scoped Classical

theorem Stage.fullBadPoolActual {K : Type} [Field K] {a : Ranked K} {n : ℕ}
    (s : Stage a n) (h : s.Valid)
    {b : Spec (CommRingCat.of K) ⟶ a.family.B} {k : ℕ}
    (points : Fin k ↪ a.family.points b) (hb : a.family.valid b)
    (xs : List ℕ) (hi : xs.length < n)
    (good : a.family.powers.good s.V points xs.reverse) :
    let bad := (Finset.range k).filter (fun x =>
      ¬ a.family.powers.good s.V points (xs ++ [x]).reverse)
    (bad = Finset.range k ↔ ∀ x : Fin k,
      ¬ a.family.powers.good s.V points (x.val :: xs.reverse)) ∧
    (s.actualLabels h (some (some ⟨xs.length, hi⟩))).family.occurs bad.card ∧
    (bad = Finset.range k →
      (s.actualLabels h (some (some ⟨xs.length, hi⟩))).family.occurs k) ∧
    (∀ x ∈ xs, x ∈ bad ↔ ¬ a.family.powers.good s.V points (x :: xs.reverse)) := by
  intro bad
  have occ := s.appendBadActual h points hb xs hi good
  have mem (x : ℕ) : x ∈ bad ↔ x < k ∧
      ¬ a.family.powers.good s.V points (x :: xs.reverse) := by
    simp only [bad, Finset.mem_filter, Finset.mem_range, List.reverse_append,
      List.reverse_singleton, List.singleton_append]
  refine ⟨⟨?_, ?_⟩, occ, ?_, ?_⟩
  · intro full x
    exact ((mem x.val).mp (by rw [full]; exact Finset.mem_range.mpr x.isLt)).2
  · intro all
    ext x
    rw [mem, Finset.mem_range]
    exact ⟨And.left, fun lt => ⟨lt, all ⟨x, lt⟩⟩⟩
  · intro full
    change (s.actualLabels h (some (some ⟨xs.length, hi⟩))).family.occurs bad.card at occ
    rw [full, Finset.card_range] at occ
    exact occ
  · intro x hx
    obtain ⟨valid, _⟩ := good
    have lt := valid x (by simpa using hx)
    exact (mem x).trans (and_iff_right lt)

end Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags
