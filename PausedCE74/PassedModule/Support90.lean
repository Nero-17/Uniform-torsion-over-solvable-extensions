import SamplesSeedRankExact
open CategoryTheory AlgebraicGeometry
namespace Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags
variable {K : Type} [Field K] [Encodable K] [DecidableEq K]
theorem fixedPrefixFiberCount90 {X : Type} {i m M : ℕ}
    (pref : Fin i → X) (points : Fin m ↪ X)
    (family : GeometricFamily K) (b : Spec (CommRingCat.of K) ⟶ family.B)
    (hb : family.valid b) (tuple : family.points b → Fin (i + 1) → X)
    (hit : ∀ j, ∃ z : family.points b, tuple z = Fin.snoc pref (points j))
    (bound : ∀ k, family.occurs k → k ≤ M) : m ≤ M := by
  choose lift hlift using hit
  have read : ∀ j, tuple (lift j) (Fin.last i) = points j := by
    intro j
    rw [hlift j]
    simp
  have inj : Function.Injective lift := by
    intro j k h
    apply points.injective
    exact (read j).symm.trans ((congrArg (fun z => tuple z (Fin.last i)) h).trans (read k))
  exact bound m ⟨b, hb, ⟨⟨lift, inj⟩⟩⟩
end Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags
