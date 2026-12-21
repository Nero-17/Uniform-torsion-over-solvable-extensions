import Q473StrataBadLift

namespace Q473Plus.Effect.FiniteProof
open CategoryTheory AlgebraicGeometry Payload Payload.GeometricFamily
  Payload.GeometricFamily.Ranked Payload.GeometricFamily.Ranked.ChildTags
set_option backward.isDefEq.respectTransparency false

theorem exceptionPathResidualNative {K : Type} [Field K] [Encodable K] [DecidableEq K]
    (root : Ranked K) (A : ∀ a : Ranked K, ∀ n, Option (SeedAtlas a n))
    (x : BranchPath) (n i : ℕ)
    (ok : atlasTest A (pathFamily root A x) n i = true)
    (ha : AtlasLocal (pathFamily root A x))
    {b : Spec (CommRingCat.of K) ⟶ (pathFamily root A x).family.B}
    (hb : (pathFamily root A x).family.valid b)
    (mem : b (IsLocalRing.closedPoint K) ∉ inv ((pathFamily root A x).family.powers.q 0) ⁻¹' (atlasStage A (pathFamily root A x) n i).V 0)
    {k : ℕ} (e : Fin k ↪ (pathFamily root A x).family.points b) :
    (pathFamily root A (descendPath x n i none)).family.occurs k := by
  let a := pathFamily root A x
  let s := atlasStage A a n i
  let V : a.family.B.Opens :=
    ⟨inv (a.family.powers.q 0) ⁻¹' s.V 0,
      ((atlasStage_sound A a n i ok).op 0 (Nat.zero_le n)).1.preimage
        (inv (a.family.powers.q 0)).continuous⟩
  let bad := (V : Set ↥a.family.B)ᶜ
  have sub : s.V 0 ⊆ a.family.powers.q 0 ⁻¹' (V : Set ↥a.family.B) := by
    intro y hy
    change inv (a.family.powers.q 0) (a.family.powers.q 0 y) ∈ s.V 0
    rw [← Scheme.Hom.comp_apply, IsIso.hom_inv_id]
    exact hy
  have outside : Disjoint bad (V : Set ↥a.family.B) :=
    Set.disjoint_left.mpr (fun _ hx hv => hx hv)
  exact exceptionPathBadLift root A x n i ok ha V sub bad outside
    hb (subset_closure (show b (IsLocalRing.closedPoint K) ∈ bad from mem)) e
end Q473Plus.Effect.FiniteProof
