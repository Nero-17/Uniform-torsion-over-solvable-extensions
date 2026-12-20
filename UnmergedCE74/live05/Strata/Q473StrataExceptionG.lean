import SearchPowerDecision
import SearchBranchClose
import AtlasVojta20Seed

namespace Q473Plus.Effect.FiniteProof
open CategoryTheory AlgebraicGeometry Payload Payload.GeometricFamily
  Payload.GeometricFamily.Ranked.ChildTags Atlas Atlas.Query Cardinal
attribute [local instance] SeedAtlas.ringR SeedAtlas.domainR SeedAtlas.alg
set_option maxHeartbeats 5500000
set_option synthInstance.maxSize 5200

theorem exceptionCheckedPathBound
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
    ∃ N, Degree.familyBound root.family N := by
  classical
  have branch : ∀ x, atlasLive root vojtaSeed x → (∃ d, leaf x d = true) ∨
      let a := pathTag root vojtaSeed x
      ∃ (n : ℕ) (C : SeedAtlas a.val n), vojtaSeed a.val n = Option.some C ∧
        ∃ L, (subfieldAtlas solvers ι empty L).dominates a.val n := by
    intro x live
    by_cases done : ∃ d, leaf x d = true
    · exact Or.inl done
    obtain ⟨n,graph,ready⟩ := positive x live done
    have present : vojtaSeed (pathFamily root vojtaSeed x) n = some ready.2.choose := by
      simp only [vojtaSeed,dif_pos ready]
    exact Or.inr ⟨n,ready.2.choose,present,checkedGraphAt_dominates solvers ι empty prime graph⟩
  obtain ⟨D,halt,bd⟩ := decided_finishedPower root vojtaSeed α f rep solvers ι empty ext
    prime refs big (fun a n C eq => vojtaSeed_compatible a.val n C eq) leaf good small branch
  exact ⟨_,bd⟩
end Q473Plus.Effect.FiniteProof
