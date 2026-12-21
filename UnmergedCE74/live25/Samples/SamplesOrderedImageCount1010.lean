import SamplesDistinctOrderedOutputs

namespace Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags
open CategoryTheory AlgebraicGeometry
theorem Stage.orderedImageCount1010 {K : Type} [Field K] {a : Ranked K} {n : ℕ}
    (s : Stage a n) (h : s.Valid)
    {b : Spec (CommRingCat.of K) ⟶ a.family.B} {k : ℕ}
    (points : Fin k ↪ a.family.points b) (hb : a.family.valid b)
    (avoid : ∀ z : Spec (CommRingCat.of K) ⟶ a.family.powers.W n,
      z ≫ a.family.powers.q n ≫ a.family.t = 𝟙 _ →
      z (IsLocalRing.closedPoint K) ∉ s.V n)
    (small : ∀ i : Fin n, ¬ (s.actualLabels h (some (some i))).family.occurs k)
    {α : Type*} (f : α → Fin k) :

    ∀ i ≤ n,
      Nat.card ↥(Set.range (fun u : Fin i → α => fun j => points (f (u j)))) =
        Nat.card ↥(Set.range f) ^ i ∧
      ∀ u : Fin i → α, ¬ a.family.powers.good s.V points
        ((List.ofFn u).map (fun x => (f x).val)).reverse := by
  obtain ⟨_, _, _, _, _, _, prefixes⟩ := s.finiteImageTerminal h points hb avoid small f
  intro i hi
  refine ⟨distinctOrderedPointOutputs points f i, ?_⟩
  intro u
  exact (prefixes (List.ofFn u) (by simpa only [List.length_ofFn] using hi)).2.2

#print axioms Stage.orderedImageCount1010
end Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags
