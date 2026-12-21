import FiberStageAppend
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
  let xs := List.ofFn (fun j : Fin i.val => (u j).val)
  have len : xs.length = i.val := by simp [xs]
  have hi : xs.length < n := by rw [len]; exact i.isLt
  have eq : (⟨xs.length,hi⟩ : Fin n) = i := Fin.ext len
  have bad := s.appendBadActual h points hb xs hi good
  rw [eq] at bad
  exact bad

#print axioms Stage.orderedPrefixPool
end Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags
