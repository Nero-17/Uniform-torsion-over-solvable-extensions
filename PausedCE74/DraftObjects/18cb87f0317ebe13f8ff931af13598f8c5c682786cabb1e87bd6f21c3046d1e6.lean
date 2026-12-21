import Q473StrataExceptionH
import SearchOccursClose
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

theorem exceptionChartChildren
    {K Ω : Type} [Field K] [NumberField K] [Encodable K] [DecidableEq K]
    [Field Ω] [Algebra K Ω] [Infinite Ω] [IsAlgClosed Ω]
    (root : Ranked K) (good : root.family.FibreAt ℂ)
    (α : K) (f : Coeff) (rep : Payload.Represents f α)
    (solvers : primeSolverReference) (ι : AlgebraicClosure K →ₐ[K] Ω)
    (empty : ∀ (L : IntermediateField K (AlgebraicClosure K)) [NumberField L]
      {X : Scheme.{0}} (π : X ⟶ Spec (CommRingCat.of L)), emptyLogReference π)
    (ext : NormalizedExtension) (prime : Atlas.Query.SimmonsTowsner Ω)
    (refs : SchemeCitations) (big : ℵ₀ < #Ω)
    {r p : BranchPath → ℕ}
    (chart : ∀ x : BranchPath, Query K (Fin (r x) ⊕ Fin (p x)))
    (enabled : BranchPath → Bool)
    (coords : ∀ x, enabled x = true →
      ∀ m : ℕ, postOccurs (pathFamily root vojtaSeed) x m →
      ∃ (z : Fin (p x) → Ω) (v : Fin m → Fin (r x) → Ω), Function.Injective v ∧
        ∀ i, holds id (chart x) (Sum.elim (v i) z))
    (positive : ∀ x, atlasLive root vojtaSeed x →
      (¬ ∃ d, occursPathLeaf (1 : K) (fieldDecision decideAtlas α f rep) chart enabled x d = true) →
      ∃ n, CheckedGraphAt (pathFamily root vojtaSeed x) n ∧
        vojtaSeedReady (pathFamily root vojtaSeed x) n) :
    (∃ N, Degree.familyBound root.family N) ∧
    ∀ (x : BranchPath) (n i : ℕ),
      atlasTest vojtaSeed (pathFamily root vojtaSeed x) n i = true →
      ∀ b : Option (Fin n),
        let child := pathFamily root vojtaSeed (descendPath x n i b)
        child.family.FibreAt ℂ ∧
          Prod.Lex (· < ·) (· < ·) child.rank (pathFamily root vojtaSeed x).rank := by
  have small := occursPathLeaf_small (Ω := Ω) root vojtaSeed (id : K → K) 1 rfl
    (fieldDecision decideAtlas α f rep)
    (fieldDecision_correct (Ω := Ω) decideAtlas α f rep decideAtlas_correct) chart enabled coords
  exact exceptionCheckedPathChildren root good α f rep solvers ι empty ext prime refs big
    (occursPathLeaf (1 : K) (fieldDecision decideAtlas α f rep) chart enabled) small positive
end Q473Plus.Effect.FiniteProof
