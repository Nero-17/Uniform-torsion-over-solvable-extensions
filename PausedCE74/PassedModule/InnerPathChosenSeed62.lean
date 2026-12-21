import Q473Plus.Effect.RunValidPlan
import Q473Plus.Effect.SeedAvoid

namespace Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags
open CategoryTheory AlgebraicGeometry Atlas
attribute [local instance] SeedAtlas.ringR SeedAtlas.domainR SeedAtlas.alg SeedAtlas.openChart
set_option synthInstance.maxSize 5200
set_option maxHeartbeats 1800000

theorem innerPathChosenSeed62 {K Ω : Type} [Field K] [NumberField K] [DecidableEq K]
    [Encodable K] [Field Ω] [Algebra K Ω] [IsAlgClosed Ω]
    {a : Ranked K} {n : ℕ} (C : SeedAtlas a n)
    (machine : Nat.Partrec.Code) (solver : Input × ℤ →. Cut)
    (impl : Implements machine solver) (generate : ℕ → Option RawRequest)
    (safe : ∀ v req, generate v = some req → planValid C Ω solver req)
    (k : ℕ) (q : Query K (Fin C.m))
    (ok : runCandidate machine (planInput generate) (compilePlan C generate) k = some q)
    (i : ℕ)
    (top : ∀ (y : Fin C.m → Ω) z, chartPoint C y z →
      z ∈ (seedStage a n C.D C.chart C.x i).V n → Atlas.Query.holds id q y)
    (z : Spec (CommRingCat.of K) ⟶ a.family.powers.W n)
    (hz : z ≫ a.family.powers.q n ≫ a.family.t = 𝟙 _) :
    z (IsLocalRing.closedPoint K) ∉ (seedStage a n C.D C.chart C.x i).V n := by
  intro hit
  obtain ⟨v,b,out,hb,ho,read⟩ := (planCandidate_exact C machine solver impl generate q).mp ⟨k,ok⟩
  obtain ⟨p,hp,valid⟩ := (safe v b hb).2 out ho
  have h : validPlanQuery C Ω q := (Option.some.inj (hp.symm.trans read)) ▸ valid
  obtain ⟨_,base,U,_,_,hq,avoid⟩ := h
  let extendPoint := Spec.map (CommRingCat.ofHom (algebraMap K Ω))
  have compat : (extendPoint ≫ z) ≫ a.family.powers.q n ≫ a.family.t = extendPoint := by
    rw [Category.assoc,hz,Category.comp_id]
  have same : (extendPoint ≫ z) (IsLocalRing.closedPoint Ω) = z (IsLocalRing.closedPoint K) := by
    exact congrArg (fun t => z t) (Subsingleton.elim
      (extendPoint (IsLocalRing.closedPoint Ω)) (IsLocalRing.closedPoint K))
  have mem : (extendPoint ≫ z) (IsLocalRing.closedPoint Ω) ∈ (seedStage a n C.D C.chart C.x i).V n :=
    by rw [same]; exact hit
  rw [seedStage_top] at mem
  obtain ⟨w,hw,_⟩ := Payload.patch_factor (a.family.powers.q n ≫ a.family.t)
    C.chart base (extendPoint ≫ z) compat _ mem
  have chart : chartPoint C (fun j => w (C.x j)) (z (IsLocalRing.closedPoint K)) := by
    refine ⟨w,fun _ => rfl,?_⟩
    change Payload.chartPoint C.chart w (IsLocalRing.closedPoint Ω) = _
    have eq : Payload.chartPoint C.chart w = extendPoint ≫ z := hw
    rw [eq]
    exact same
  exact (avoid z hz) ((hq _ _ chart).mp (top _ _ chart hit))

#print axioms innerPathChosenSeed62
end Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags
