import Q473StrataExceptionC
import Q473StrataExceptionB
import SearchPath
import AtlasSeed22Actual
import CommonNodeStage
import CommonNodeResult
import Q473StrataException
import CommonSourceCut
namespace Q473Plus.Effect.FiniteProof
open NumberField CategoryTheory AlgebraicGeometry Payload Payload.GeometricFamily
  Payload.GeometricFamily.Ranked Payload.GeometricFamily.Ranked.ChildTags Atlas Cardinal Project19
attribute [local instance] SeedAtlas.ringR SeedAtlas.domainR SeedAtlas.alg SourceCut.finite
set_option maxHeartbeats 2500000
set_option synthInstance.maxSize 5200

variable {K Ω : Type} [Field K] [NumberField K] [Encodable K] [DecidableEq K]
    [Field Ω] [Algebra K Ω] [IsAlgClosed Ω] [Infinite Ω]
    (solver : Input × ℤ →. Cut) (D : AtlasFieldDisc K Ω solver)
    (ext : NormalizedExtension) (large : ℵ₀ < #Ω)
    (ref : Atlas.Query.SimmonsTowsner Ω) (refs : SchemeCitations)

variable (machine : Nat.Partrec.Code)
theorem SourceCut.exceptionChildBound (impl : Implements machine solver) (s : SourceCut K)
    (h : D.dominates s.a s.n) (root : Ranked K) (good : root.family.FibreAt ℂ)
    (x : BranchPath) (n i : ℕ) (b : Option (Fin n))
    (ok : atlasTest vojtaSeed (pathFamily root vojtaSeed x) n i = true)
    (same : s.a = ((atlasStage vojtaSeed (pathFamily root vojtaSeed x) n i).realizedBranch
      (atlasStage_sound vojtaSeed _ _ _ ok) b).val)
    (ih : ∀ b : Ranked K, Prod.Lex (· < ·) (· < ·) b.rank s.a.rank →
      b.family.FibreAt ℂ → ∃ N, Degree.familyBound b.family N) :
    ∃ k q, s.result solver D ext large ref refs machine k =
      some ⟨s.C.m,.both (patchBase s.C.E) q⟩ ∧
      ∃ i, seedValid s.C.x s.C.E s.C.rel i = true ∧
        let st := seedStage s.a s.n s.C.D s.C.chart s.C.x i
        ∃ val : st.Valid, ∃ w : Option (Fin s.n) → ℕ,
          (∀ j, Degree.familyBound (st.realizedBranch val j).val.family (w j)) ∧
          Degree.familyBound s.a.family (nodeBound w) := by
  have node : s.a = pathFamily root vojtaSeed (descendPath x n i b) :=
    same.trans (path_labels root vojtaSeed x n i ok b).symm
  exact s.exceptionPathBound solver D ext large ref refs machine impl h root good
    (descendPath x n i b) node ih
end Q473Plus.Effect.FiniteProof
