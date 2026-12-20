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

theorem uniformRequest23 :
    let g := fun x => (D x).generate (s x).C (s x).base ext large ref refs
    let test := fun x v => (g x v).isSome
    Computable₂ test →
    Partrec (SearchEffective23Min.first test) ∧
      ∀ x, (D x).dominates (s x).a (s x).n →
        (SearchEffective23Min.first test x).Dom ∧
        ∀ v ∈ SearchEffective23Min.first test x,
          (∀ j < v, g x j = none) ∧
          ∃ b out q, g x v = some b ∧ out ∈ solver (requestPayload b) ∧
            readPlan (s x).C b.1 out = some q ∧ validPlanQuery (s x).C Ω q := by
  intro g test h
  refine ⟨SearchEffective23Min.recursive h,?_⟩
  intro x dom
  obtain ⟨k,b,hb⟩ := (D x).hit (s x).C (s x).base ext large ref refs dom
  constructor
  · apply (SearchEffective23Min.terminates test x).mpr
    exact ⟨k,Option.isSome_iff_exists.mpr ⟨b,hb⟩⟩
  · intro v hv
    obtain ⟨hit,earlier⟩ := (SearchEffective23Min.specification test x v).mp hv
    refine ⟨?_,?_⟩
    · intro j hj
      have no : (g x j).isSome = false := earlier j hj
      cases he : g x j with
      | none => rfl
      | some u => rw [he] at no; contradiction
    · obtain ⟨u,hu⟩ := Option.isSome_iff_exists.mp (show (g x v).isSome = true from hit)
      obtain ⟨out,q,ho,hq,valid⟩ := SourceCut.requestStep23 solver (D x) ext large ref refs (s x) v u hu
      exact ⟨u,out,q,hu,ho,hq,valid⟩

#print axioms uniformRequest23
end Q473Plus.Effect.FiniteProof
