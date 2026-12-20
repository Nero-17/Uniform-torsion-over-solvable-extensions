import CommonDominantFieldCount
import AtlasVojta20Projection
namespace Q473Plus.Effect.FiniteProof
open NumberField CategoryTheory AlgebraicGeometry Payload Payload.GeometricFamily
  Payload.GeometricFamily.Ranked Payload.GeometricFamily.Ranked.ChildTags Atlas Cardinal Project19
attribute [local instance] SeedAtlas.ringR SeedAtlas.domainR SeedAtlas.alg SourceCut.finite
set_option maxHeartbeats 3400000
set_option synthInstance.maxSize 5200
variable {K Ω : Type} [Field K] [NumberField K] [Encodable K] [DecidableEq K]
    [Field Ω] [Algebra K Ω] [IsAlgClosed Ω]

def SourceCut.staged (s : SourceCut K) (Ω : Type) [Field Ω] [Algebra K Ω] [IsAlgClosed Ω]
    (q : Query K (Fin s.C.m)) : Prop :=
  ∃ U : Set ↥(s.a.family.powers.W s.n), IsOpen U ∧ U.Nonempty ∧
    (∀ (y : Fin s.C.m → Ω) z, chartPoint s.C y z → (Atlas.Query.holds id q y ↔ z ∈ U)) ∧
    ∃ i, seedValid s.C.x s.C.E s.C.rel i = true ∧
      let stage := seedStage s.a s.n s.C.D s.C.chart s.C.x i
      stage.V s.n ⊆ U ∧ ∃ val : stage.Valid,
        (∀ z : Spec (CommRingCat.of K) ⟶ s.a.family.powers.W s.n,
          z ≫ s.a.family.powers.q s.n ≫ s.a.family.t = 𝟙 _ → z (IsLocalRing.closedPoint K) ∉ stage.V s.n) ∧
        ∀ j : Option (Fin s.n), Prod.Lex (· < ·) (· < ·) (stage.realizedBranch val j).val.rank s.a.rank

theorem SourceCut.stage_of_valid (s : SourceCut K) (q : Query K (Fin s.C.m))
    (hq : validPlanQuery s.C Ω q) : s.staged Ω q := by
  obtain ⟨_,_,U,op,ne,sem,avoid⟩ := hq
  obtain ⟨i,ok,val,sub,avoids⟩ := seed_avoid s.C U op ne avoid
  refine ⟨U,op,ne,sem,i,ok,sub,val,avoids,?_⟩
  intro j
  let stage := seedStage s.a s.n s.C.D s.C.chart s.C.x i
  exact (stage.realizedBranch val j).property
#print axioms SourceCut.stage_of_valid
end Q473Plus.Effect.FiniteProof
