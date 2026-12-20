import SearchRealized
import SearchProjection

namespace Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags
open CategoryTheory AlgebraicGeometry FiniteProof
open scoped Classical

theorem Stage.orderedPrefixPool {K : Type} [Field K] {a : Ranked K} {n : ℕ}
    (s : Stage a n) (h : s.Valid)
    {b : Spec (CommRingCat.of K) ⟶ a.family.B} {k : ℕ}
    (points : Fin k ↪ a.family.points b) (hb : a.family.valid b)
    (i : Fin n) (u : Fin i.val → Fin k)
    (good : a.family.powers.good s.V points (List.ofFn (fun j => (u j).val)).reverse) :
    (s.actualLabels h (some (some i))).family.occurs
      ((Finset.range k).filter (fun x => ¬ a.family.powers.good s.V points
        ((List.ofFn (fun j => (u j).val) ++ [x]).reverse))).card := by
  let xs := (List.ofFn (fun j => (u j).val)).reverse
  have len : xs.length = i.val := by simp [xs]
  have hg : a.family.powers.good s.V points xs := good
  have bad : (a.family.powers.fibrePart s.V xs.length).occurs
      ((Finset.range k).filter (fun x => ¬ a.family.powers.good s.V points
        (x :: xs))).card := by
    apply a.family.powers.bad_sample s.V points hb xs hg.1 hg.2
    · exact fun x hx => Finset.mem_range.mp (Finset.mem_filter.mp hx).1
    · exact fun x hx => (Finset.mem_filter.mp hx).2
  rw [len] at bad
  apply actualSmaller_occurs (s.branch h (some i)) (h.op i.val i.isLt.le).1
    (h.op _ i.isLt).1.isClosed_compl
  simpa [xs, List.reverse_append] using bad

#print axioms Stage.orderedPrefixPool
end Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags
