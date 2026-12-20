import SearchRealized
import Q473Plus.Effect.FibreTower

namespace Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags
open CategoryTheory AlgebraicGeometry FiniteProof
open scoped Classical

theorem Stage.appendBadActual {K : Type} [Field K] {a : Ranked K} {n : ℕ}
    (s : Stage a n) (h : s.Valid)
    {b : Spec (CommRingCat.of K) ⟶ a.family.B} {k : ℕ}
    (points : Fin k ↪ a.family.points b) (hb : a.family.valid b)
    (xs : List ℕ) (hi : xs.length < n)
    (good : a.family.powers.good s.V points xs.reverse) :
    (s.actualLabels h (some (some ⟨xs.length, hi⟩))).family.occurs
      ((Finset.range k).filter (fun x =>
        ¬ a.family.powers.good s.V points (xs ++ [x]).reverse)).card := by
  obtain ⟨hx, hit⟩ := good
  apply actualSmaller_occurs (s.branch h (some ⟨xs.length, hi⟩))
    (h.op xs.length hi.le).1 (h.op _ hi).1.isClosed_compl
  have bad := a.family.powers.bad_sample s.V points hb xs.reverse hx hit
    ((Finset.range k).filter (fun x =>
      ¬ a.family.powers.good s.V points (xs ++ [x]).reverse))
    (fun _ ha => Finset.mem_range.mp (Finset.mem_filter.mp ha).1)
    (fun _ ha => by simpa [List.reverse_append] using (Finset.mem_filter.mp ha).2)
  rw [List.length_reverse] at bad
  exact bad

end Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags
