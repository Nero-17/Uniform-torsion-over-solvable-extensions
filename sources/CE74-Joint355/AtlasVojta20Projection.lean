import AtlasVojta20Cut
import Q473Plus.Effect.ComplexAffine
import Q473Plus.Effect.TargetStage
namespace Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags
open TensorProduct NumberField CategoryTheory CategoryTheory.Limits AlgebraicGeometry Atlas Cardinal
attribute [local instance] SeedAtlas.ringR SeedAtlas.domainR SeedAtlas.alg
set_option maxHeartbeats 3800000
set_option synthInstance.maxSize 4500
variable {K Ω : Type} [Field K] [CharZero K] [Encodable K] [DecidableEq K]
    [Field Ω] [Algebra K Ω] [IsAlgClosed Ω] (solver : Input × ℤ →. Cut)
variable {solver} (D : AtlasFieldDisc K Ω solver) {a₀ : Ranked K} {n : ℕ} (C : SeedAtlas a₀ n)
    [LocallyOfFiniteType (a₀.family.powers.q n ≫ a₀.family.t)]
    (base : C.chart ≫ (a₀.family.powers.q n ≫ a₀.family.t) =
      Spec.map (CommRingCat.ofHom (algebraMap K C.R)))
    (ext : NormalizedExtension) (large : ℵ₀ < #Ω)
    (ref : Atlas.Query.SimmonsTowsner Ω) (refs : SchemeCitations)

theorem AtlasFieldDisc.firstVojtaProjection (machine : Nat.Partrec.Code)
    (impl : Implements machine solver) (h : D.dominates a₀ n) (ha : ComplexPromised a₀) :
    ∃ v req out q k,
      D.generate C base ext large ref refs v = some req ∧
      out ∈ solver (requestPayload req) ∧ readPlan C req.1 out = some q ∧
      runCandidate machine (planInput (D.generate C base ext large ref refs))
        (compilePlan C (D.generate C base ext large ref refs)) k = some q ∧
      ∃ Z : Set ↥(a₀.family.powers.W n), IsClosed Z ∧ Zᶜ.Nonempty ∧
        (∀ (y : Fin C.m → Ω) z, chartPoint C y z → (Atlas.Query.holds id q y ↔ z ∉ Z)) ∧
        ∃ i, seedValid C.x C.E C.rel i = true ∧
          let s := seedStage a₀ n C.D C.chart C.x i
          s.V n ⊆ Zᶜ ∧ ∃ valid : s.Valid,
            let child : Option (Fin n) → Subtype (@ComplexPromised K _) := fun j =>
              ⟨(s.realizedBranch valid j).val,s.branchComplex valid ha j⟩
            let c := Candidate.projection n (child none) (fun j => child (some j))
            realizedStep ComplexPromised ⟨a₀,ha⟩ c ∧
              Candidate.decreases (measure ComplexPromised) ⟨a₀,ha⟩ c = true := by
  obtain ⟨v,req,out,q,k,gen,ho,read,hk,Z,closed,ne,holds,cover⟩ :=
    D.firstVojtaCut C base ext large ref refs machine impl h
  obtain ⟨i,ok,val,sub,avoid⟩ := seed_avoid C Zᶜ closed.isOpen_compl ne (by
    intro z hz mem
    exact mem (cover z hz))
  refine ⟨v,req,out,q,k,gen,ho,read,hk,Z,closed,ne,holds,i,ok,sub,val,?_⟩
  let s := seedStage a₀ n C.D C.chart C.x i
  intro child c
  constructor
  · exact (s.realizedProjection val avoid).1
  · simp only [c,Candidate.decreases,Bool.and_eq_true_iff,decide_eq_true_eq]
    exact ⟨Candidate.drops_complete (measure ComplexPromised) (s.realizedBranch val none).property,
      fun j => Candidate.drops_complete (measure ComplexPromised) (s.realizedBranch val (some j)).property⟩

#print axioms AtlasFieldDisc.firstVojtaProjection
end Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags
