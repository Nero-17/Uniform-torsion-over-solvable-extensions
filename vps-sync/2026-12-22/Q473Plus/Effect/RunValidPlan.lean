import Q473Plus.Effect.PlanValid
import Q473Plus.Effect.Search
namespace Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags
open CategoryTheory AlgebraicGeometry Atlas
attribute [local instance] SeedAtlas.ringR SeedAtlas.domainR SeedAtlas.alg
variable {K : Type} [Field K] [Encodable K] {a : Ranked K} {n : ℕ} (C : SeedAtlas a n)
  (Ω : Type) [Field Ω] [Algebra K Ω]

def validPlanQuery (q : Query K (Fin C.m)) : Prop :=
  let π := a.family.powers.q n ≫ a.family.t
  LocallyOfFiniteType π ∧ C.chart ≫ π = Spec.map (CommRingCat.ofHom (algebraMap K C.R)) ∧
  ∃ U : Set ↥(a.family.powers.W n), IsOpen U ∧ U.Nonempty ∧
    (∀ (y : Fin C.m → Ω) z, chartPoint C y z → (Atlas.Query.holds id q y ↔ z ∈ U)) ∧
    ∀ z : Spec (CommRingCat.of K) ⟶ a.family.powers.W n,
      z ≫ π = 𝟙 _ → z (IsLocalRing.closedPoint K) ∉ U

set_option synthInstance.maxSize 3000 in
set_option maxHeartbeats 1500000 in
def runValidPlan (machine : Nat.Partrec.Code) (solver : Input × ℤ →. Cut)
    (impl : Implements machine solver) (generate : ℕ → Option RawRequest)
    (safe : ∀ v req, generate v = some req → planValid C Ω solver req)
    (hit : ∃ v req, generate v = some req) :
    {q : Query K (Fin C.m) // validPlanQuery C Ω q} := by
  let run := runCandidate machine (planInput generate) (compilePlan C generate)
  have found : ∃ k, (run k).isSome = true := by
    obtain ⟨v,b,hb⟩ := hit
    obtain ⟨⟨out,ho⟩,good⟩ := safe v b hb
    obtain ⟨q,hq,_⟩ := good out ho
    obtain ⟨k,hk⟩ := (planCandidate_exact C machine solver impl generate q).mpr
      ⟨v,b,out,hb,ho,hq⟩
    exact ⟨k,by rw [show run k = some q from hk]; rfl⟩
  let k := scan (fun i => (run i).isSome) found 0 (Nat.zero_le _)
  let q := (run k.val).get k.property.1
  refine ⟨q,?_⟩
  have hq : run k.val = some q := (Option.some_get k.property.1).symm
  obtain ⟨v,b,out,hb,ho,read⟩ := (planCandidate_exact C machine solver impl generate q).mp
    ⟨k.val,hq⟩
  obtain ⟨p,hp,valid⟩ := (safe v b hb).2 out ho
  exact (Option.some.inj (hp.symm.trans read)) ▸ valid
end Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags
