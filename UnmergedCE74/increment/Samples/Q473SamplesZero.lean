import A1010

namespace Q473Plus.Effect.FiniteProof
open CategoryTheory AlgebraicGeometry

-- The empty prefix stays over the original base point. The exceptional
-- branch of projection_sample returns that point and the same fibre sample.
theorem projection_sample_zero_return {K α : Type} [Field K]
    (family : α → Payload.GeometricFamily K) (a b : α)
    (V : ∀ i, Set ↥((family a).powers.W i))
    (base : family b = (family a).powers.basePart V)
    (avoid : ∀ z : Spec (CommRingCat.of K) ⟶ (family a).powers.W 0,
      z ≫ (family a).powers.q 0 ≫ (family a).t = 𝟙 _ →
      z (IsLocalRing.closedPoint K) ∉ V 0)
    (m : ℕ) (hm : (family a).occurs m) : (family b).occurs m := by
  obtain ⟨s, op, size, exceptional, _, top⟩ :=
    projection_sample family a b [] V base
      (by intro i hi; exact (Nat.not_lt_zero i hi).elim) avoid m hm
  subst m
  exact exceptional (top [] rfl (by simp))

theorem projection_sample_zero_bound {K α : Type} [Field K]
    (family : α → Payload.GeometricFamily K) (a b : α)
    (V : ∀ i, Set ↥((family a).powers.W i))
    (base : family b = (family a).powers.basePart V)
    (avoid : ∀ z : Spec (CommRingCat.of K) ⟶ (family a).powers.W 0,
      z ≫ (family a).powers.q 0 ≫ (family a).t = 𝟙 _ →
      z (IsLocalRing.closedPoint K) ∉ V 0)
    (M : ℕ) (bound : ∀ m, (family b).occurs m → m ≤ M) :
    ∀ m, (family a).occurs m → m ≤ M := by
  intro m hm
  exact bound m (projection_sample_zero_return family a b V base avoid m hm)

end Q473Plus.Effect.FiniteProof
