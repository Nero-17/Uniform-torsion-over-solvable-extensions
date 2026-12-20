import Q473StrataExceptionE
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
include ext large ref refs in
theorem exceptionPathInduction (impl : Implements machine solver)
    (root : Ranked K) (good : root.family.FibreAt ℂ)
    (splitNode : ∀ x : BranchPath,
      (∃ N, Degree.familyBound (pathFamily root vojtaSeed x).family N) ∨
      ∃ s : SourceCut K, D.dominates s.a s.n ∧ s.a = pathFamily root vojtaSeed x ∧
        ∀ i, seedValid s.C.x s.C.E s.C.rel i = true →
          let st := seedStage s.a s.n s.C.D s.C.chart s.C.x i
          ∀ val : st.Valid, ∀ j : Option (Fin s.n),
            (st.realizedBranch val j).val = pathFamily root vojtaSeed (descendPath x s.n i j)) :
    ∃ N, Degree.familyBound root.family N := by
  have wf : WellFounded (Prod.Lex (· < ·) (· < ·) : (ℕ × ℕ) → (ℕ × ℕ) → Prop) :=
    (inferInstance : WellFoundedRelation (ℕ × ℕ)).wf
  have allNodes (r : ℕ × ℕ) : ∀ x : BranchPath, (pathFamily root vojtaSeed x).rank = r →
      ∃ N, Degree.familyBound (pathFamily root vojtaSeed x).family N := by
    induction r using wf.induction with
    | h r ih =>
      intro x hx
      rcases splitNode x with leaf | ⟨s,dom,same,labels⟩
      · exact leaf
      have branches : ∀ i, seedValid s.C.x s.C.E s.C.rel i = true →
          let st := seedStage s.a s.n s.C.D s.C.chart s.C.x i
          ∀ val : st.Valid, ∀ j : Option (Fin s.n),
            let b := (st.realizedBranch val j).val
            Prod.Lex (· < ·) (· < ·) b.rank s.a.rank →
            b.family.FibreAt ℂ → ∃ N, Degree.familyBound b.family N := by
        intro i ok st val j b drop _
        have eq : b = pathFamily root vojtaSeed (descendPath x s.n i j) := labels i ok val j
        have lt : Prod.Lex (· < ·) (· < ·) b.rank r := by
          rw [← hx, ← same]
          exact drop
        rw [eq]
        exact ih b.rank lt _ (congrArg (fun a : Ranked K => a.rank) eq.symm)
      obtain ⟨_,_,_,_,_,_,w,_,bd⟩ :=
        s.exceptionReachableBound solver D ext large ref refs machine impl dom root good x same branches
      exact ⟨nodeBound w,bd⟩
  exact allNodes root.rank [] rfl
end Q473Plus.Effect.FiniteProof

