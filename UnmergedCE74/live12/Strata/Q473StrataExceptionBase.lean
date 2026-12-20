import SearchPath
namespace Q473Plus.Effect.FiniteProof
open Payload Payload.GeometricFamily Payload.GeometricFamily.Ranked
  Payload.GeometricFamily.Ranked.ChildTags

theorem exceptionBaseRecursion {K : Type} [Field K] [Encodable K] [DecidableEq K]
    (root : Ranked K) (A : ∀ a : Ranked K, ∀ n, Option (SeedAtlas a n))
    (good : root.family.FibreAt ℂ) (x : BranchPath) (n i : ℕ)
    (ok : atlasTest A (pathFamily root A x) n i = true)
    (ih : ∀ y : BranchPath, Prod.Lex (· < ·) (· < ·)
      (pathFamily root A y).rank (pathFamily root A x).rank →
      (pathFamily root A y).family.FibreAt ℂ →
      ∃ d, Degree.familyBound (pathFamily root A y).family d) :
    let child := ((atlasStage A (pathFamily root A x) n i).realizedBranch
      (atlasStage_sound A _ _ _ ok) none).val
    pathFamily root A (descendPath x n i none) = child ∧
      child.family.FibreAt ℂ ∧ ∃ d, Degree.familyBound child.family d := by
  intro child
  have label : pathFamily root A (descendPath x n i none) = child :=
    path_labels root A x n i ok none
  refine ⟨label, ?_⟩
  rw [← label]
  have regular := path_good root A good (descendPath x n i none)
  refine ⟨regular, ih _ ?_ regular⟩
  rw [label]
  exact ((atlasStage A (pathFamily root A x) n i).realizedBranch
    (atlasStage_sound A _ _ _ ok) none).property

end Q473Plus.Effect.FiniteProof
