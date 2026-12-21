import Q473StrataResidualNative

namespace Q473Plus.Effect.FiniteProof
open CategoryTheory AlgebraicGeometry Payload Payload.GeometricFamily
  Payload.GeometricFamily.Ranked Payload.GeometricFamily.Ranked.ChildTags
set_option backward.isDefEq.respectTransparency false

theorem exceptionPathResidualBoundNative {K : Type} [Field K] [Encodable K] [DecidableEq K]
    (root : Ranked K) (A : ∀ a : Ranked K, ∀ n, Option (SeedAtlas a n))
    (x : BranchPath) (n i : ℕ)
    (ok : atlasTest A (pathFamily root A x) n i = true)
    (ha : AtlasLocal (pathFamily root A x))
    {b : Spec (CommRingCat.of K) ⟶ (pathFamily root A x).family.B}
    (hb : (pathFamily root A x).family.valid b)
    (mem : b (IsLocalRing.closedPoint K) ∉ inv ((pathFamily root A x).family.powers.q 0) ⁻¹' (atlasStage A (pathFamily root A x) n i).V 0)
    {k : ℕ} (e : Fin k ↪ (pathFamily root A x).family.points b) :
    ∀ m, Tree (pathFamily root A (descendPath x n i none)) m → k ≤ m := by
  intro m tm
  obtain ⟨z,hz,⟨v⟩⟩ := exceptionPathResidualNative root A x n i ok ha hb mem e
  obtain ⟨fin,le⟩ := tm.sound z hz
  letI := fin
  have bound := Nat.card_le_card_of_injective v v.injective
  exact le_trans (by simpa only [Nat.card_fin] using bound) le
end Q473Plus.Effect.FiniteProof
