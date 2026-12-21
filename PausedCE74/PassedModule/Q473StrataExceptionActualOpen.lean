import AtlasPowerBase
import SearchPath
namespace Q473Plus.Effect.FiniteProof
open CategoryTheory AlgebraicGeometry Payload Payload.GeometricFamily
  Payload.GeometricFamily.Ranked Payload.GeometricFamily.Ranked.ChildTags
set_option backward.isDefEq.respectTransparency false

theorem exceptionActualOpen {K : Type} [Field K] [Encodable K] [DecidableEq K]
    (root : Ranked K) (A : ∀ a : Ranked K, ∀ n, Option (SeedAtlas a n))
    (x : BranchPath) (n i : ℕ)
    (ok : atlasTest A (pathFamily root A x) n i = true)
    (ha : AtlasLocal (pathFamily root A x)) :
    let a := pathFamily root A x
    let s := atlasStage A a n i
    let U := inv (a.family.powers.q 0) ⁻¹' s.V 0
    let c := pathFamily root A (descendPath x n i none)
    IsOpen U ∧ U.Nonempty ∧
      c.family = a.family.closedRebase
        (a.residualBase s.V ((atlasStage_sound A a n i ok).op 0 (Nat.zero_le n)).1) ∧
      AtlasLocal c ∧ c.r = a.r ∧ c.d = a.d.pred := by
  intro a s U c
  have h : s.Valid := atlasStage_sound A a n i ok
  obtain ⟨op, ne⟩ := h.op 0 (Nat.zero_le n)
  have label : c = (s.realizedBranch h none).val := path_labels root A x n i ok none
  rw [label]
  refine ⟨op.preimage (inv (a.family.powers.q 0)).continuous, ?_, rfl,
    Stage.atlasBase ha s h, rfl, rfl⟩
  obtain ⟨y, hy⟩ := ne
  refine ⟨a.family.powers.q 0 y, ?_⟩
  change inv (a.family.powers.q 0) (a.family.powers.q 0 y) ∈ s.V 0
  rw [← Scheme.Hom.comp_apply, IsIso.hom_inv_id]
  exact hy
end Q473Plus.Effect.FiniteProof
