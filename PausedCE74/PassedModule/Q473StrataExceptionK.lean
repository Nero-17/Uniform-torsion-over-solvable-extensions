import AtlasBaseOpen
import Q473StrataExceptionI
import Q473StrataExceptionH
import SearchOccursClose
import Q473StrataExceptionG
import SearchPowerDecision
import SearchBranchClose
import AtlasVojta20Seed

namespace Q473Plus.Effect.FiniteProof
open CategoryTheory AlgebraicGeometry Payload Payload.GeometricFamily
  Payload.GeometricFamily.Ranked Payload.GeometricFamily.Ranked.ChildTags Atlas Atlas.Query Cardinal
attribute [local instance] SeedAtlas.ringR SeedAtlas.domainR SeedAtlas.alg
set_option maxHeartbeats 5500000
set_option synthInstance.maxSize 5200

theorem exceptionFibreChildren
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
    (embed : ∀ x, enabled x = true →
      ∀ b, (pathFamily root vojtaSeed x).family.valid b →
      ∃ (z : Fin (p x) → Ω)
        (e : (pathFamily root vojtaSeed x).family.points b ↪ (Fin (r x) → Ω)),
        ∀ y, holds id (chart x) (Sum.elim (e y) z))
    (positive : ∀ x, atlasLive root vojtaSeed x →
      (¬ ∃ d, occursPathLeaf (1 : K) (fieldDecision decideAtlas α f rep) chart enabled x d = true) →
      let a := pathFamily root vojtaSeed x
      Q473Plus.Effect.Payload.GeometricFamily.Ranked.AtlasLocal a ∧ IsIntegral a.family.B ∧ GeometricallyIntegral a.family.π ∧
      Smooth a.family.π ∧ 0 < a.r ∧ 0 < a.d ∧
      topologicalKrullDim a.family.B ≤ a.d.pred ∧
      (∀ b, topologicalKrullDim ↥(a.family.π ⁻¹' {b}) < a.r) ∧
      ∃ n, CheckedGraphAt a n) :
    (∃ N, Degree.familyBound root.family N) ∧
    ∀ (x : BranchPath) (n i : ℕ),
      atlasTest vojtaSeed (pathFamily root vojtaSeed x) n i = true →
      ∀ b : Option (Fin n),
        let child := pathFamily root vojtaSeed (descendPath x n i b)
        child.family.FibreAt ℂ ∧
          Prod.Lex (· < ·) (· < ·) child.rank (pathFamily root vojtaSeed x).rank := by
  refine exceptionChartChildren root good α f rep solvers ι empty ext prime refs big
    chart enabled ?_ ?_
  · intro x en m hm
    obtain ⟨b,hb,⟨v⟩⟩ := hm
    obtain ⟨z,e,he⟩ := embed x en b hb
    exact ⟨z,fun j => e (v j),e.injective.comp v.injective,fun j => he (v j)⟩
  · intro x live miss
    obtain ⟨ha,ib,gi,sm,hr,hd,dim,bd,n,graph⟩ := positive x live miss
    let a := pathFamily root vojtaSeed x
    letI : IsIntegral a.family.B := ib
    letI : GeometricallyIntegral a.family.π := gi
    letI : Smooth a.family.π := sm
    have active := vojtaSeed_active a ha hr hd dim bd n
    refine ⟨n,graph,?_⟩
    by_contra hn
    change ¬ vojtaSeedReady a n at hn
    simp only [vojtaSeed,dif_neg hn,Option.isSome_none,Bool.false_eq_true] at active
end Q473Plus.Effect.FiniteProof


