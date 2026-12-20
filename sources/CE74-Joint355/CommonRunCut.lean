import CommonCheckedAvoid
import SearchProject21QueryCode
namespace Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags
open CategoryTheory AlgebraicGeometry Atlas
attribute [local instance] SeedAtlas.ringR SeedAtlas.domainR SeedAtlas.alg SeedAtlas.openChart
variable {K Ω : Type} [Field K] [NumberField K] [DecidableEq K] [Encodable K]
    [Field Ω] [Algebra K Ω] [IsAlgClosed Ω] {a : Ranked K} {n : ℕ} (C : SeedAtlas a n)
set_option synthInstance.maxSize 4500
set_option maxHeartbeats 1800000

def runCut (machine : Nat.Partrec.Code) (generate : ℕ → Option RawRequest)
    (k : ℕ) : Option (Σ r : ℕ, Query K (Fin r)) :=
  (runCandidate machine (planInput generate) (compilePlan C generate) k).map
    (fun q => ⟨C.m,.both (patchBase C.E) q⟩)

theorem runCut_safe (machine : Nat.Partrec.Code) (solver : Input × ℤ →. Cut)
    (impl : Implements machine solver) (generate : ℕ → Option RawRequest)
    (safe : ∀ v req, generate v = some req → planValid C Ω solver req)
    (k : ℕ) (r : ℕ) (q : Query K (Fin r)) (ok : runCut C machine generate k = some ⟨r,q⟩)
    (x : Fin r → K) :
    ¬ Atlas.Query.holds id q (algebraMap K (AlgebraicClosure K) ∘ x) := by
  obtain ⟨p,hp,eq⟩ := Option.map_eq_some_iff.mp ok
  cases eq
  exact checkedAvoid C machine solver impl generate safe k p hp x

theorem runCut_hit (machine : Nat.Partrec.Code) (solver : Input × ℤ →. Cut)
    (impl : Implements machine solver) (generate : ℕ → Option RawRequest)
    (safe : ∀ v req, generate v = some req → planValid C Ω solver req)
    (hit : ∃ v req, generate v = some req) :
    ∃ k q, runCut C machine generate k = some ⟨C.m,.both (patchBase C.E) q⟩ ∧
      validPlanQuery C Ω q := by
  obtain ⟨v,b,hb⟩ := hit
  obtain ⟨⟨out,ho⟩,good⟩ := safe v b hb
  obtain ⟨q,hq,h⟩ := good out ho
  obtain ⟨k,hk⟩ := (planCandidate_exact C machine solver impl generate q).mpr
    ⟨v,b,out,hb,ho,hq⟩
  exact ⟨k,q,by rw [runCut,hk]; rfl,h⟩

#print axioms runCut_safe
#print axioms runCut_hit
end Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags
