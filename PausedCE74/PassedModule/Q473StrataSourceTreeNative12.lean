import Q473StrataSourcePullNative09
namespace Q473Plus.Effect.Payload.GeometricFamily.Ranked
open CategoryTheory AlgebraicGeometry
theorem sourcePullTreeNative12 {K : Type} [Field K] (a c : Ranked K)
    {Y : Scheme.{0}} (i : Y ⟶ a.family.X) [Mono i]
    (lift : ∀ x : Spec (CommRingCat.of K) ⟶ a.family.X,
      ∃ y : Spec (CommRingCat.of K) ⟶ Y, y ≫ i = x)
    (eq : c.family = a.family.sourcePullNative09 i) {m : ℕ}
    (tm : Tree c m) : Tree a m := by
  refine Tree.node a (.finite m) ?_ (fun _ => none) m rfl ?_
  · intro j hj
    have occ : c.family.occurs j := by
      rw [eq]
      exact (a.family.sourcePullOccursNative09 i lift j).2 hj
    obtain ⟨b,hb,⟨e⟩⟩ := occ
    obtain ⟨fin,le⟩ := tm.sound b hb
    letI := fin
    exact .finite (le_trans
      (by simpa using Nat.card_le_card_of_injective e e.injective) le)
  · intro z hz
    cases hz
end Q473Plus.Effect.Payload.GeometricFamily.Ranked
