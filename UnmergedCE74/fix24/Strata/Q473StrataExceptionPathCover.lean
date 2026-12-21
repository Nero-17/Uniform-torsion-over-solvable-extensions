import AtlasPowerBase
import SearchPath

namespace Q473Plus.Effect.FiniteProof
open CategoryTheory AlgebraicGeometry Payload Payload.GeometricFamily
  Payload.GeometricFamily.Ranked Payload.GeometricFamily.Ranked.ChildTags
set_option backward.isDefEq.respectTransparency false

theorem exceptionPathCover {K : Type} [Field K] [Encodable K] [DecidableEq K]
    (root : Ranked K) (A : ∀ a : Ranked K, ∀ n, Option (SeedAtlas a n))
    (x : BranchPath) (n i : ℕ)
    (ok : atlasTest A (pathFamily root A x) n i = true)
    (ha : AtlasLocal (pathFamily root A x))
    (V : (pathFamily root A x).family.B.Opens)
    (sub : (atlasStage A (pathFamily root A x) n i).V 0 ⊆
      (pathFamily root A x).family.powers.q 0 ⁻¹' (V : Set ↥(pathFamily root A x).family.B)) :
    let a := pathFamily root A x
    let s := atlasStage A a n i
    let c := pathFamily root A (descendPath x n i none)
    (V : Set ↥a.family.B)ᶜ ⊆ (inv (a.family.powers.q 0) ⁻¹' s.V 0)ᶜ ∧
      c.family = a.family.closedRebase
        (a.residualBase s.V ((atlasStage_sound A a n i ok).op 0 (Nat.zero_le n)).1) ∧
      AtlasLocal c ∧ c.r = a.r ∧ c.d = a.d.pred := by
  intro a s c
  have label : c = (s.realizedBranch (atlasStage_sound A a n i ok) none).val :=
    path_labels root A x n i ok none
  rw [label]
  refine ⟨?_, rfl, Stage.atlasBase ha s (atlasStage_sound A a n i ok), rfl, rfl⟩
  intro y hy hu
  apply hy
  have mem : a.family.powers.q 0 (inv (a.family.powers.q 0) y) ∈ V := sub hu
  rw [← Scheme.Hom.comp_apply, IsIso.inv_hom_id] at mem
  exact mem

end Q473Plus.Effect.FiniteProof
