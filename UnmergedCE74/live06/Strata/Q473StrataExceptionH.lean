import Q473StrataExceptionG
import SearchPowerDecision
import SearchBranchClose
import AtlasVojta20Seed

namespace Q473Plus.Effect.FiniteProof
open CategoryTheory AlgebraicGeometry Payload Payload.GeometricFamily
  Payload.GeometricFamily.Ranked.ChildTags Atlas Atlas.Query Cardinal
attribute [local instance] SeedAtlas.ringR SeedAtlas.domainR SeedAtlas.alg
set_option maxHeartbeats 5500000
set_option synthInstance.maxSize 5200

theorem exceptionCheckedPathChildren
    {K Ω : Type} [Field K] [NumberField K] [Encodable K] [DecidableEq K]
    [Field Ω] [Algebra K Ω] [Infinite Ω] [IsAlgClosed Ω]
    (root : Ranked K) (good : root.family.FibreAt ℂ)
    (α : K) (f : Coeff) (rep : Payload.Represents f α)
    (solvers : primeSolverReference) (ι : AlgebraicClosure K →ₐ[K] Ω)
    (empty : ∀ (L : IntermediateField K (AlgebraicClosure K)) [NumberField L]
      {X : Scheme.{0}} (π : X ⟶ Spec (CommRingCat.of L)), emptyLogReference π)
    (ext : NormalizedExtension) (prime : Atlas.Query.SimmonsTowsner Ω)
    (refs : SchemeCitations) (big : ℵ₀ < #Ω)
    (leaf : BranchPath → ℕ → Bool)
    (small : ∀ x d, leaf x d = true → Degree.familyBound (pathFamily root vojtaSeed x).family d)
    (positive : ∀ x, atlasLive root vojtaSeed x → (¬ ∃ d, leaf x d = true) →
      ∃ n, CheckedGraphAt (pathFamily root vojtaSeed x) n ∧
        vojtaSeedReady (pathFamily root vojtaSeed x) n) :
    (∃ N, Degree.familyBound root.family N) ∧
    ∀ (x : BranchPath) (n i : ℕ),
      atlasTest vojtaSeed (pathFamily root vojtaSeed x) n i = true →
      ∀ b : Option (Fin n),
        let child := pathFamily root vojtaSeed (descendPath x n i b)
        child.family.FibreAt ℂ ∧
          Prod.Lex (· < ·) (· < ·) child.rank (pathFamily root vojtaSeed x).rank := by
  refine ⟨exceptionCheckedPathBound root good α f rep solvers ι empty ext prime refs big
    leaf small positive,?_⟩
  intro x n i ok b child
  refine ⟨path_good root vojtaSeed good (descendPath x n i b),?_⟩
  change Prod.Lex (· < ·) (· < ·)
    (pathFamily root vojtaSeed (descendPath x n i b)).rank (pathFamily root vojtaSeed x).rank
  rw [path_labels root vojtaSeed x n i ok b]
  exact ((atlasStage vojtaSeed (pathFamily root vojtaSeed x) n i).realizedBranch
    (atlasStage_sound vojtaSeed _ _ _ ok) b).property
end Q473Plus.Effect.FiniteProof
