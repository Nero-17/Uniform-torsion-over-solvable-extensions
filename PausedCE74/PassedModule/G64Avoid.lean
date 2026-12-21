import FiberStageAllPrefixes

namespace Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags
open CategoryTheory AlgebraicGeometry FiniteProof

variable {K : Type} [Field K] {a : Ranked K} {n : ℕ}

theorem Stage.g64AvoidOfSubset (s : Stage a n)
    {U : Set (a.family.powers.W n)} (sub : s.V n ⊆ U)
    (avoid : ∀ z : Spec (CommRingCat.of K) ⟶ a.family.powers.W n,
      z ≫ a.family.powers.q n ≫ a.family.t = 𝟙 _ →
      z (IsLocalRing.closedPoint K) ∉ U) :
    ∀ z : Spec (CommRingCat.of K) ⟶ a.family.powers.W n,
      z ≫ a.family.powers.q n ≫ a.family.t = 𝟙 _ →
      z (IsLocalRing.closedPoint K) ∉ s.V n :=
  fun z hz hit => avoid z hz (sub hit)

theorem Stage.g64AvoidOfEq (s : Stage a n)
    {U : Set (a.family.powers.W n)} (eq : s.V n = U)
    (avoid : ∀ z : Spec (CommRingCat.of K) ⟶ a.family.powers.W n,
      z ≫ a.family.powers.q n ≫ a.family.t = 𝟙 _ →
      z (IsLocalRing.closedPoint K) ∉ U) :
    ∀ z : Spec (CommRingCat.of K) ⟶ a.family.powers.W n,
      z ≫ a.family.powers.q n ≫ a.family.t = 𝟙 _ →
      z (IsLocalRing.closedPoint K) ∉ s.V n :=
  s.g64AvoidOfSubset (U := U) (fun _ hit => eq ▸ hit) avoid

theorem Stage.g64PrefixesOfSubset (s : Stage a n) (h : s.Valid)
    {b : Spec (CommRingCat.of K) ⟶ a.family.B} {k : ℕ}
    (points : Fin k ↪ a.family.points b) (hb : a.family.valid b)
    {U : Set (a.family.powers.W n)} (sub : s.V n ⊆ U)
    (avoid : ∀ z : Spec (CommRingCat.of K) ⟶ a.family.powers.W n,
      z ≫ a.family.powers.q n ≫ a.family.t = 𝟙 _ →
      z (IsLocalRing.closedPoint K) ∉ U)
    (small : ∀ i : Fin n, ¬ (s.actualLabels h (some (some i))).family.occurs k) :
    ∀ xs : List ℕ, xs.length ≤ n → ¬ a.family.powers.good s.V points xs.reverse :=
  s.allActualPrefixesAvoid h points hb (s.g64AvoidOfSubset sub avoid) small

end Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags
