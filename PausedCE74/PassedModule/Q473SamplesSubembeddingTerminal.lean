import FiberStageAllPrefixes
import Q473SamplesTupleNatural

namespace Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags
open CategoryTheory AlgebraicGeometry

theorem Stage.subembeddingTerminalPrefixes {K : Type} [Field K] {a : Ranked K} {n : ℕ}
    (s : Stage a n) (h : s.Valid)
    {b : Spec (CommRingCat.of K) ⟶ a.family.B} {k r : ℕ}
    (points : Fin k ↪ a.family.points b) (hb : a.family.valid b)
    (e : Fin r ↪ Fin k)
    (avoid : ∀ z : Spec (CommRingCat.of K) ⟶ a.family.powers.W n,
      z ≫ a.family.powers.q n ≫ a.family.t = 𝟙 _ →
      z (IsLocalRing.closedPoint K) ∉ s.V n)
    (small : ∀ i : Fin n, ¬ (s.actualLabels h (some (some i))).family.occurs k)
    (xs : List (Fin r)) (le : xs.length ≤ n) :
    ¬ a.family.powers.good s.V (e.trans points) (xs.map Fin.val).reverse := by
  intro hg
  have rel := a.family.powers.good_subembedding points e s.V xs.reverse
  have sub : a.family.powers.good s.V (e.trans points) (xs.reverse.map Fin.val) := by
    simpa only [List.map_reverse] using hg
  have full := rel.mp sub
  apply s.allActualPrefixesAvoid h points hb avoid small
    (xs.map (fun j => (e j).val)) (by simpa only [List.length_map] using le)
  simpa only [List.map_reverse] using full

#print axioms Stage.subembeddingTerminalPrefixes
end Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags
