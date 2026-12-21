import AtlasPowerBase
import SearchPath

namespace Q473Plus.Effect.FiniteProof
open CategoryTheory AlgebraicGeometry Payload Payload.GeometricFamily
  Payload.GeometricFamily.Ranked Payload.GeometricFamily.Ranked.ChildTags
set_option backward.isDefEq.respectTransparency false

theorem testedZeroPowerOpen {K : Type} [Field K] [Encodable K] [DecidableEq K]
    (root : Ranked K) (A : ∀ a : Ranked K, ∀ n, Option (SeedAtlas a n))
    (x : BranchPath) (n i : ℕ)
    (ok : atlasTest A (pathFamily root A x) n i = true)
    (V : (pathFamily root A x).family.B.Opens) :
    let a := pathFamily root A x
    let s := atlasStage A a n i
    let U := inv (a.family.powers.q 0) ⁻¹' s.V 0
    IsOpen U ∧ U.Nonempty ∧
      (U ⊆ (V : Set ↥a.family.B) ↔
        s.V 0 ⊆ a.family.powers.q 0 ⁻¹' (V : Set ↥a.family.B)) ∧
      Prod.Lex (· < ·) (· < ·)
        (pathFamily root A (descendPath x n i none)).rank a.rank := by
  intro a s U
  have h := atlasStage_sound A a n i ok
  have hv := h.op 0 (Nat.zero_le n)
  refine ⟨hv.1.preimage (inv (a.family.powers.q 0)).continuous, ?_, ?_, ?_⟩
  · obtain ⟨y, hy⟩ := hv.2
    refine ⟨a.family.powers.q 0 y, ?_⟩
    change inv (a.family.powers.q 0) (a.family.powers.q 0 y) ∈ s.V 0
    rw [← Scheme.Hom.comp_apply, IsIso.hom_inv_id]
    exact hy
  · constructor
    · intro sub y hy
      change a.family.powers.q 0 y ∈ V
      apply sub
      change inv (a.family.powers.q 0) (a.family.powers.q 0 y) ∈ s.V 0
      rw [← Scheme.Hom.comp_apply, IsIso.hom_inv_id]
      exact hy
    · intro sub b hb
      have mem : a.family.powers.q 0 (inv (a.family.powers.q 0) b) ∈ V := sub hb
      rw [← Scheme.Hom.comp_apply, IsIso.inv_hom_id] at mem
      exact mem
  · rw [path_labels root A x n i ok none]
    exact (s.realizedBranch h none).property

end Q473Plus.Effect.FiniteProof

