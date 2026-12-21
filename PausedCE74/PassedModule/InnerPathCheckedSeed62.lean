import Q473Plus.Effect.RunValidPlan
import Q473Plus.Effect.SeedAvoid

namespace Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags
open CategoryTheory AlgebraicGeometry Atlas
attribute [local instance] SeedAtlas.ringR SeedAtlas.domainR SeedAtlas.alg SeedAtlas.openChart
set_option synthInstance.maxSize 5200
set_option maxHeartbeats 1800000

theorem innerPathCheckedSeed62 {K Ω : Type} [Field K] [NumberField K] [DecidableEq K]
    [Encodable K] [Field Ω] [Algebra K Ω] [IsAlgClosed Ω]
    {a : Ranked K} {n : ℕ} (C : SeedAtlas a n)
    (machine : Nat.Partrec.Code) (solver : Input × ℤ →. Cut)
    (impl : Implements machine solver) (generate : ℕ → Option RawRequest)
    (safe : ∀ v req, generate v = some req → planValid C Ω solver req)
    (k : ℕ) (q : Query K (Fin C.m))
    (ok : runCandidate machine (planInput generate) (compilePlan C generate) k = some q) :
    ∃ i, seedValid C.x C.E C.rel i = true ∧
      let s := seedStage a n C.D C.chart C.x i
      s.Valid ∧
      (∀ (y : Fin C.m → Ω) z, chartPoint C y z → z ∈ s.V n → Atlas.Query.holds id q y) ∧
      (∀ z : Spec (CommRingCat.of K) ⟶ a.family.powers.W n,
        z ≫ a.family.powers.q n ≫ a.family.t = 𝟙 _ →
        z (IsLocalRing.closedPoint K) ∉ s.V n) := by
  obtain ⟨v,b,out,hb,ho,read⟩ := (planCandidate_exact C machine solver impl generate q).mp ⟨k,ok⟩
  obtain ⟨p,hp,valid⟩ := (safe v b hb).2 out ho
  have h : validPlanQuery C Ω q := (Option.some.inj (hp.symm.trans read)) ▸ valid
  obtain ⟨_,_,U,op,ne,hq,avoid⟩ := h
  obtain ⟨i,test,val,sub,off⟩ := seed_avoid C U op ne (by
    intro z hz hit
    exact (avoid z hz) hit)
  exact ⟨i,test,val,fun y z chart hit => (hq y z chart).mpr (sub hit),off⟩

#print axioms innerPathCheckedSeed62
end Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags
