import Q473SamplesCanonical

namespace Q473Plus.Effect.FiniteProof
open CategoryTheory AlgebraicGeometry

theorem projection_bound_empty_canonical {K : Type} [Field K]
    (F : Payload.GeometricFamily K)
    (V : ∀ i, Set ↥(F.powers.W i))
    (avoid : ∀ z : Spec (CommRingCat.of K) ⟶ F.powers.W 0,
      z ≫ F.powers.q 0 ≫ F.t = 𝟙 _ →
      z (IsLocalRing.closedPoint K) ∉ V 0)
    (B : ℕ)
    (baseBound : ∀ k, (F.powers.basePart V).occurs k → k ≤ B)
    (m : ℕ) (hm : F.occurs m) : m ≤ B := by
  have childBound : ∀ i < 0, ∀ k, (F.powers.fibrePart V i).occurs k → k ≤ 0 := by
    intro i hi
    exact (Nat.not_lt_zero i hi).elim
  simpa only [max_eq_left (Nat.zero_le B)] using
    projection_bound_canonical_children F 0 V avoid B 0 baseBound childBound m hm

end Q473Plus.Effect.FiniteProof
