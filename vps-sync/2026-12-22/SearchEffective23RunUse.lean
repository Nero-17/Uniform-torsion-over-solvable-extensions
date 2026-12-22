import SearchEffective23RunTrial
import SearchEffective23Uniform
import SearchEffective23First
import SearchEffective23Step
namespace Q473Plus.Effect.FiniteProof
open NumberField CategoryTheory AlgebraicGeometry Payload Payload.GeometricFamily
  Payload.GeometricFamily.Ranked Payload.GeometricFamily.Ranked.ChildTags Atlas Cardinal Project19
attribute [local instance] SeedAtlas.ringR SeedAtlas.domainR SeedAtlas.alg SourceCut.finite
set_option maxHeartbeats 3000000
set_option synthInstance.maxSize 5200
variable {K Ω : Type} [Field K] [NumberField K] [Encodable K] [DecidableEq K]
    [Field Ω] [Algebra K Ω] [IsAlgClosed Ω] [Infinite Ω]
    (solver : Input × ℤ →. Cut) (D : ℕ → AtlasFieldDisc K Ω solver)
    (ext : NormalizedExtension) (large : ℵ₀ < #Ω)
    (ref : Atlas.Query.SimmonsTowsner Ω) (refs : SchemeCitations)
    (s : ℕ → SourceCut K)

theorem uniformRequestCanonical23 :
    let g := fun x => (D x).generate (s x).C (s x).base ext large ref refs
    let test := fun x v => (g x v).isSome
    Computable₂ (fun x v => (D x).runTrial23 (s x).C (s x).base ext large ref refs v) →
    Partrec (SearchEffective23Min.first test) ∧
      ∀ x, (D x).dominates (s x).a (s x).n →
        (SearchEffective23Min.first test x).Dom ∧
        ∀ v ∈ SearchEffective23Min.first test x,
          (∀ j < v, g x j = none) ∧
          ∃ b out q, g x v = some b ∧ out ∈ solver (requestPayload b) ∧
            readPlan (s x).C b.1 out = some q ∧ validPlanQuery (s x).C Ω q := by
  intro g test h
  apply uniformRequest23 solver D ext large ref refs s
  simpa only [AtlasFieldDisc.generate_isSome23] using h

#print axioms uniformRequestCanonical23
end Q473Plus.Effect.FiniteProof

