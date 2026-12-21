import SamplesPrefixStop

namespace Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags
open CategoryTheory AlgebraicGeometry

theorem Stage.actualTopTuple91 {K : Type} [Field K] {a : Ranked K} {n : ℕ}
    (s : Stage a n)
    {b : Spec (CommRingCat.of K) ⟶ a.family.B} {k : ℕ}
    (points : Fin k ↪ a.family.points b) (hb : b ≫ a.family.t = 𝟙 _)
    (avoid : ∀ z : Spec (CommRingCat.of K) ⟶ a.family.powers.W n,
      z ≫ a.family.powers.q n ≫ a.family.t = 𝟙 _ →
      z (IsLocalRing.closedPoint K) ∉ s.V n)
    (xs : List ℕ) (hlen : xs.length = n) :
    ¬ a.family.powers.good s.V points xs.reverse := by
  rintro ⟨hx,hit⟩
  have top : ∀ j, j = n → ∀ z : Spec (CommRingCat.of K) ⟶ a.family.powers.W j,
      z ≫ a.family.powers.q j ≫ a.family.t = 𝟙 _ →
      z (IsLocalRing.closedPoint K) ∉ s.V j := by
    intro j hj
    subst j
    exact avoid
  exact top _ (by simpa using hlen : xs.reverse.length = n)
    (a.family.powers.tuple points xs.reverse hx).val
    (by rw [← Category.assoc, (a.family.powers.tuple points xs.reverse hx).property, hb]) hit

#print axioms Stage.actualTopTuple91
end Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags
