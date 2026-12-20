import CommonSourceCut
namespace Q473Plus.Effect.FiniteProof
open NumberField CategoryTheory AlgebraicGeometry Payload Payload.GeometricFamily
  Payload.GeometricFamily.Ranked Payload.GeometricFamily.Ranked.ChildTags Atlas Cardinal Project19
attribute [local instance] SeedAtlas.ringR SeedAtlas.domainR SeedAtlas.alg SourceCut.finite
set_option maxHeartbeats 2500000
set_option synthInstance.maxSize 5200

def requestWindow (g : ℕ → Option RawRequest) (k : ℕ) : List RawRequest :=
  (List.range k).filterMap g

theorem requestWindow_spec (g : ℕ → Option RawRequest) (k : ℕ) (b : RawRequest) :
    b ∈ requestWindow g k ↔ ∃ v < k, g v = some b := by
  simp only [requestWindow, List.mem_filterMap, List.mem_range]

variable {K Ω : Type} [Field K] [NumberField K] [Encodable K] [DecidableEq K]
    [Field Ω] [Algebra K Ω] [IsAlgClosed Ω] [Infinite Ω]
    (solver : Input × ℤ →. Cut) (D : AtlasFieldDisc K Ω solver)
    (ext : NormalizedExtension) (large : ℵ₀ < #Ω)
    (ref : Atlas.Query.SimmonsTowsner Ω) (refs : SchemeCitations)

theorem SourceCut.window (s : SourceCut K) (h : D.dominates s.a s.n) :
    let g := D.generate s.C s.base ext large ref refs
    (∀ k b, b ∈ requestWindow g k → planValid s.C Ω solver b) ∧
    ∃ k b, ∀ j ≥ k, b ∈ requestWindow g j := by
  intro g
  constructor
  · intro k b hb
    obtain ⟨v,_,hv⟩ := (requestWindow_spec g k b).mp hb
    exact D.safe s.C s.base ext large ref refs v b hv
  · obtain ⟨v,b,hv⟩ := D.hit s.C s.base ext large ref refs h
    exact ⟨v+1,b,fun j hj => (requestWindow_spec g j b).mpr ⟨v,hj,hv⟩⟩

#print axioms SourceCut.window
end Q473Plus.Effect.FiniteProof
