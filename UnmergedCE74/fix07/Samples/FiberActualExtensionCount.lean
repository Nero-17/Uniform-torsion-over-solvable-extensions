import FiberStageAppend

namespace Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags
open CategoryTheory AlgebraicGeometry FiniteProof
open scoped Classical

theorem Stage.actualExtensionCount {K : Type} [Field K] {a : Ranked K} {n : ℕ}
    (s : Stage a n) (h : s.Valid)
    {b : Spec (CommRingCat.of K) ⟶ a.family.B} {k : ℕ}
    (points : Fin k ↪ a.family.points b) (hb : a.family.valid b)
    (xs : List ℕ) (hi : xs.length < n)
    (good : a.family.powers.good s.V points xs.reverse)
    (M : ℕ) (bound : ∀ m, (s.actualLabels h (some (some ⟨xs.length, hi⟩))).family.occurs m → m ≤ M) :
    let extendsAt := fun x => a.family.powers.good s.V points (xs ++ [x]).reverse
    let successful := ((Finset.range k).filter extendsAt).card
    (s.actualLabels h (some (some ⟨xs.length, hi⟩))).family.occurs (k - successful) ∧
    k - M ≤ successful := by
  intro extendsAt successful
  have occ := s.appendBadActual h points hb xs hi good
  have count : successful + ((Finset.range k).filter (fun x => ¬ extendsAt x)).card = k := by
    simpa only [Finset.card_range] using
      (Finset.card_filter_add_card_filter_not (s := Finset.range k) extendsAt)
  have eq : k - successful = ((Finset.range k).filter (fun x => ¬ extendsAt x)).card := by omega
  have actual : (s.actualLabels h (some (some ⟨xs.length, hi⟩))).family.occurs (k - successful) := by
    rw [eq]
    exact occ
  have le := bound _ actual
  exact ⟨actual, by omega⟩

end Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags
