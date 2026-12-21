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
theorem SourceCut.exceptionReachableBound (impl : Implements machine solver) (s : SourceCut K)
    (h : D.dominates s.a s.n) (root : Ranked K) (good : root.family.FibreAt ℂ)
    (x : BranchPath) (same : s.a = pathFamily root vojtaSeed x)
    (ih : ∀ i, seedValid s.C.x s.C.E s.C.rel i = true →
      let st := seedStage s.a s.n s.C.D s.C.chart s.C.x i
      ∀ val : st.Valid, ∀ j : Option (Fin s.n),
        let b := (st.realizedBranch val j).val
        Prod.Lex (· < ·) (· < ·) b.rank s.a.rank →
        b.family.FibreAt ℂ → ∃ N, Degree.familyBound b.family N) :
    ∃ k q, s.result solver D ext large ref refs machine k =
      some ⟨s.C.m,.both (patchBase s.C.E) q⟩ ∧
      ∃ i, seedValid s.C.x s.C.E s.C.rel i = true ∧
        let st := seedStage s.a s.n s.C.D s.C.chart s.C.x i
        ∃ val : st.Valid, ∃ w : Option (Fin s.n) → ℕ,
          (∀ j, Degree.familyBound (st.realizedBranch val j).val.family (w j)) ∧
          Degree.familyBound (pathFamily root vojtaSeed x).family (nodeBound w) := by
  classical
  have atNode : s.a.family.FibreAt ℂ := by
    rw [same]
    exact path_good root vojtaSeed good x
  obtain ⟨k,q,hk,hq⟩ := s.hit solver D ext large ref refs machine impl h
  obtain ⟨U,op,ne,sem,i,ok,sub,val,avoid,drop⟩ := s.stage_of_valid q hq
  let st := seedStage s.a s.n s.C.D s.C.chart s.C.x i
  have rule := st.actual_rule val atNode (st.finite_rule val avoid).2
  have child (j : Option (Fin s.n)) :
      ∃ N, Degree.familyBound (st.realizedBranch val j).val.family N :=
    ih i ok val j (drop j) (rule.1 j).2
  choose w hw using child
  refine ⟨k,q,hk,i,ok,val,w,hw,?_⟩
  rw [← same]
  exact st.node_correct val rule.2 w hw
end Q473Plus.Effect.FiniteProof
