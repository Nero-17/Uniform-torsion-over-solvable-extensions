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
theorem SourceCut.hit (impl : Implements machine solver) (s : SourceCut K)
    (h : D.dominates s.a s.n) :
    ∃ k q, s.result solver D ext large ref refs machine k =
      some ⟨s.C.m,.both (patchBase s.C.E) q⟩ ∧ validPlanQuery s.C Ω q :=
  runCut_hit s.C machine solver impl _ (D.safe s.C s.base ext large ref refs)
    (D.hit s.C s.base ext large ref refs h)

def nodeResult (atlas : ℕ → AtlasFieldDisc K Ω solver)
    (source : ℕ → Option (SourceCut K)) (t : ℕ) : Option (CutResult K) :=
  let p := Nat.unpair t
  let q := Nat.unpair p.2
  (source p.1).bind (fun s => s.result solver (atlas q.1) ext large ref refs machine q.2)

theorem nodeResult_safe (impl : Implements machine solver)
    (atlas : ℕ → AtlasFieldDisc K Ω solver) (source : ℕ → Option (SourceCut K))
    (t r : ℕ) (q : Query K (Fin r))
    (ok : nodeResult solver ext large ref refs machine atlas source t = some ⟨r,q⟩)
    (x : Fin r → K) :
    ¬ Atlas.Query.holds id q (algebraMap K (AlgebraicClosure K) ∘ x) := by
  obtain ⟨s,_,hs⟩ := Option.bind_eq_some_iff.mp ok
  exact s.safe solver _ ext large ref refs machine impl _ r q hs x

theorem nodeResult_hit (impl : Implements machine solver)
    (atlas : ℕ → AtlasFieldDisc K Ω solver) (source : ℕ → Option (SourceCut K))
    (i j : ℕ) (s : SourceCut K) (hs : source i = some s) (h : (atlas j).dominates s.a s.n) :
    ∃ t q, nodeResult solver ext large ref refs machine atlas source t =
      some ⟨s.C.m,.both (patchBase s.C.E) q⟩ ∧ validPlanQuery s.C Ω q := by
  obtain ⟨k,q,hk,hq⟩ := s.hit solver (atlas j) ext large ref refs machine impl h
  refine ⟨Nat.pair i (Nat.pair j k),q,?_,hq⟩
  simpa only [nodeResult,Nat.unpair_pair,hs,Option.bind_some] using hk
#print axioms nodeResult_safe
#print axioms nodeResult_hit
end Q473Plus.Effect.FiniteProof
