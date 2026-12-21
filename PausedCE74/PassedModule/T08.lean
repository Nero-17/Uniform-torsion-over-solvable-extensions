import SamplesPrefixStop
import G64Avoid

namespace Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags
open CategoryTheory AlgebraicGeometry FiniteProof

theorem Stage.prefixStopActualBound {K : Type} [Field K] {a : Ranked K} {n m : ℕ}
    (s : Stage a n) (h : s.Valid)
    {b : Spec (CommRingCat.of K) ⟶ a.family.B}
    (points : Fin m ↪ a.family.points b) (hb : a.family.valid b)
    {U : Set (a.family.powers.W n)} (sub : s.V n ⊆ U)
    (avoidU : ∀ z : Spec (CommRingCat.of K) ⟶ a.family.powers.W n,
      z ≫ a.family.powers.q n ≫ a.family.t = 𝟙 _ →
      z (IsLocalRing.closedPoint K) ∉ U)
    (xs : List ℕ) (le : xs.length ≤ n)
    (good : a.family.powers.good s.V points xs.reverse)
    (bound : Fin n → ℕ) (M B : ℕ) (upper : ∀ i, bound i ≤ M)
    (child : ∀ i : Fin n, ∀ k, (s.actualLabels h (some (some i))).family.occurs k →
      k ≤ bound i) :
    ∃ ys : List ℕ, ∃ hi : ys.length < n, List.IsPrefix xs ys ∧
      a.family.powers.good s.V points ys.reverse ∧
      (∀ x < m, ¬ a.family.powers.good s.V points (ys ++ [x]).reverse) ∧
      (s.actualLabels h (some (some ⟨ys.length, hi⟩))).family.occurs m ∧
      m ≤ bound ⟨ys.length, hi⟩ ∧ bound ⟨ys.length, hi⟩ ≤ M ∧ m ≤ max M B := by
  obtain ⟨ys,hi,hp,hg,stop,actual⟩ :=
    s.prefixStop h points hb (s.g64AvoidOfSubset sub avoidU) xs le good
  have atStop := child ⟨ys.length, hi⟩ m actual
  have atMost := upper ⟨ys.length, hi⟩
  exact ⟨ys,hi,hp,hg,stop,actual,atStop,atMost,
    (atStop.trans atMost).trans (le_max_left M B)⟩

#print axioms Stage.prefixStopActualBound
end Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags
