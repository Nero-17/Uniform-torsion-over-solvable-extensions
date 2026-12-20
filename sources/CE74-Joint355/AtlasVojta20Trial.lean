import AtlasVojta20Projection
namespace Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags
open TensorProduct NumberField CategoryTheory CategoryTheory.Limits AlgebraicGeometry Atlas Cardinal
attribute [local instance] SeedAtlas.ringR SeedAtlas.domainR SeedAtlas.alg
set_option maxHeartbeats 3800000
set_option synthInstance.maxSize 4500
variable {K Ω : Type} [Field K] [CharZero K] [Encodable K] [DecidableEq K]
    [Field Ω] [Algebra K Ω] [IsAlgClosed Ω] (solver : Input × ℤ →. Cut)
variable {solver} (D : AtlasFieldDisc K Ω solver) [Countable K]
    (root : Ranked K) (A : ∀ a : Ranked K, ∀ n, Option (SeedAtlas a n))
    (a : Subtype (generated root (rebuilt A))) {n : ℕ} (C : SeedAtlas a.val n)
    [LocallyOfFiniteType (a.val.family.powers.q n ≫ a.val.family.t)]
    (base : C.chart ≫ (a.val.family.powers.q n ≫ a.val.family.t) =
      Spec.map (CommRingCat.ofHom (algebraMap K C.R)))
    (ext : NormalizedExtension) (large : ℵ₀ < #Ω)
    (ref : Atlas.Query.SimmonsTowsner Ω) (refs : SchemeCitations)

theorem AtlasFieldDisc.firstVojtaTrial (machine : Nat.Partrec.Code)
    (impl : Implements machine solver) (h : D.dominates a.val n) (ha : ComplexPromised a.val)
    (present : A a.val n = some C) (solve : Query K Empty → Bool)
    (correct : ∀ q, solve q = true ↔ Atlas.Query.holds id q (Empty.elim : Empty → Ω))
    (target : ∀ b : Subtype (generated root (rebuilt A)), ∀ m,
      (E : SeedAtlas b.val m) → ℕ → Option (Query K (Fin E.m)))
    (localRun : target a n C = runCandidate machine (planInput (D.generate C base ext large ref refs))
      (compilePlan C (D.generate C base ext large ref refs))) :
    ∃ v req out q k,
      D.generate C base ext large ref refs v = some req ∧
      out ∈ solver (requestPayload req) ∧ readPlan C req.1 out = some q ∧
      runCandidate machine (planInput (D.generate C base ext large ref refs))
        (compilePlan C (D.generate C base ext large ref refs)) k = some q ∧
      ∃ Z : Set ↥(a.val.family.powers.W n), IsClosed Z ∧ Zᶜ.Nonempty ∧
        (∀ (y : Fin C.m → Ω) z, chartPoint C y z → (Atlas.Query.holds id q y ↔ z ∉ Z)) ∧
        ∃ i, rebuiltTrial root A (rebuiltCheck root A solve target) a n i k = true ∧ seedValid C.x C.E C.rel i = true ∧
          let s := seedStage a.val n C.D C.chart C.x i
          s.V n ⊆ Zᶜ ∧ ∃ valid : s.Valid,
            let child : Option (Fin n) → Subtype (@ComplexPromised K _) := fun j =>
              ⟨(s.realizedBranch valid j).val,s.branchComplex valid ha j⟩
            let c := Candidate.projection n (child none) (fun j => child (some j))
            realizedStep ComplexPromised ⟨a.val,ha⟩ c ∧
              Candidate.decreases (measure ComplexPromised) ⟨a.val,ha⟩ c = true := by
  obtain ⟨v,req,out,q,k,gen,ho,read,hk,Z,closed,ne,holds,i,ok,sub,step⟩ :=
    D.firstVojtaProjection C base ext large ref refs machine impl h ha
  refine ⟨v,req,out,q,k,gen,ho,read,hk,Z,closed,ne,holds,i,?_,ok,sub,step⟩
  apply Bool.and_eq_true_iff.mpr
  refine ⟨by simpa only [atlasTest,present] using ok,?_⟩
  have hq : target a n C k = some q := by rw [localRun]; exact hk
  apply (rebuiltCheck_iff root A solve target large correct a n C present
    (a.val.family.powers.q n ≫ a.val.family.t) base k q hq Zᶜ holds i).mpr
  simpa only [atlasStage,present] using sub

#print axioms AtlasFieldDisc.firstVojtaTrial
end Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags
