import CommonSourceCut
namespace Q473Plus.Effect.FiniteProof
open NumberField CategoryTheory AlgebraicGeometry Payload Payload.GeometricFamily
  Payload.GeometricFamily.Ranked Payload.GeometricFamily.Ranked.ChildTags Atlas Cardinal Project19
attribute [local instance] SeedAtlas.ringR SeedAtlas.domainR SeedAtlas.alg SourceCut.finite
set_option synthInstance.maxSize 5200
variable {K Ω : Type} [Field K] [NumberField K] [Encodable K] [DecidableEq K]
    [Field Ω] [Algebra K Ω] [IsAlgClosed Ω]

theorem SourceCut.requestStep23 (solver : Input × ℤ →. Cut) (D : AtlasFieldDisc K Ω solver)
    (ext : NormalizedExtension) (large : ℵ₀ < #Ω)
    (ref : Atlas.Query.SimmonsTowsner Ω) (refs : SchemeCitations)
    (s : SourceCut K) (v : ℕ) (b : RawRequest)
    (hit : D.generate s.C s.base ext large ref refs v = some b) :
    ∃ out q, out ∈ solver (requestPayload b) ∧
      readPlan s.C b.1 out = some q ∧ validPlanQuery s.C Ω q := by
  have valid := D.safe s.C s.base ext large ref refs v b hit
  obtain ⟨out, ho⟩ := valid.1
  obtain ⟨q, read, good⟩ := valid.2 out ho
  exact ⟨out, q, ho, read, good⟩

#print axioms SourceCut.requestStep23
end Q473Plus.Effect.FiniteProof
