import SearchNodeEnd
import PositiveSeed
import SearchNode
import Q473Plus.Effect.SeedAvoid
import Q473Plus.Effect.FixedPower
import Q473Plus.Effect.RealizedTarget
namespace Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags
open CategoryTheory.Limits CategoryTheory AlgebraicGeometry Atlas Atlas.Query
attribute [local instance] SeedAtlas.ringR SeedAtlas.domainR SeedAtlas.alg
variable {K : Type} [Field K] [Encodable K] [DecidableEq K] {a : Ranked K} {n : ℕ}

set_option maxHeartbeats 1800000 in
theorem positive_actual_sample_bound (C : SeedAtlas a n)
    (good : a.family.FibreAt ℂ)
    {L I : Type} [Field L] [NumberField L] [DecidableEq L] [Fintype I]
    (f : Spec (CommRingCat.of L) ⟶ Spec (CommRingCat.of K))
    {Y T : Scheme.{0}} [IsIntegral T]
    (j : Y ⟶ pullback (a.family.powers.q n ≫ a.family.t) f) [IsOpenImmersion j]
    (p : Y ⟶ T) [IsDominant p] (t : T ⟶ Spec (CommRingCat.of L))
    (compat : p ≫ t = j ≫ pullback.snd _ f)
    (g : T ⟶ projective I) [IsProper t] [Smooth t] [IsClosedImmersion (prod.lift t g)]
    (empty : emptyLogReference t) (solvers : primeSolverReference)
    (citations : SchemeCitations) {dim : ℕ} (hd : 0 < dim)
    (dimension : topologicalKrullDim T = dim)
    (general : ∃ D, fixedCanonical t D ∧ ratioDimension t D = dim)
    (ext : NormalizedExtension) :

    ExactAnswer t solvers (fun Z =>
      let U := pullback.fst (a.family.powers.q n ≫ a.family.t) f '' (j '' (p ⁻¹' Zᶜ))
      IsOpen U ∧ U.Nonempty ∧
    ∃ i, seedValid C.x C.E C.rel i = true ∧
      let s := seedStage a n C.D C.chart C.x i
      ∃ h : s.Valid, s.V n ⊆ U ∧
      (∀ y, Prod.Lex (· < ·) (· < ·) (s.actualLabels h (some y)).rank a.rank ∧
        (s.actualLabels h (some y)).family.FibreAt ℂ) ∧
      (∀ m, a.family.occurs m →
        FiniteProof.sampleCheck (fun y => (s.actualLabels h y).family.occurs) m
          (.project (some none) (stageFibres n))) ∧
      ∀ w : Option (Fin n) → ℕ,
        (∀ i, Degree.familyBound (s.realizedBranch h i).val.family (w i)) →
        Degree.familyBound a.family (nodeBound w)) := by
  obtain ⟨R,ring,dom,alg,k,imm,r,base,op,ne,i,test,valid,sub,_,sample⟩ :=
    positive_stage_rule C f j p t compat g empty solvers citations hd dimension general ext
  let s := seedStage a n C.D C.chart C.x i
  have rule := s.actual_rule valid good sample
  exact ⟨R,ring,dom,alg,k,imm,r,base,op,ne,i,test,valid,sub,
    rule.1,rule.2,s.node_correct valid rule.2⟩
end Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags
