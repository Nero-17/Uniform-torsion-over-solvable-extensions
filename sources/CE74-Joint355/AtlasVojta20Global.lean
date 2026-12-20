import AtlasVojta20Trial
import SearchDiscRebuilt
namespace Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags
open TensorProduct NumberField CategoryTheory CategoryTheory.Limits AlgebraicGeometry Atlas Cardinal
attribute [local instance] SeedAtlas.ringR SeedAtlas.domainR SeedAtlas.alg
set_option maxHeartbeats 3800000
set_option synthInstance.maxSize 4500
variable {K Ω : Type} [Field K] [CharZero K] [Encodable K] [DecidableEq K]
    [Field Ω] [Algebra K Ω] [IsAlgClosed Ω] (solver : Input × ℤ →. Cut)
variable {solver} [Countable K] [Infinite Ω]
    (root : Ranked K) (A : ∀ a : Ranked K, ∀ n, Option (SeedAtlas a n))
    (D : ℕ → AtlasFieldDisc K Ω solver)
    (ext : NormalizedExtension) (large : ℵ₀ < #Ω)
    (ref : Atlas.Query.SimmonsTowsner Ω) (refs : SchemeCitations)
    (compatible : ∀ a : Subtype (generated root (rebuilt A)), ∀ n (C : SeedAtlas a.val n),
      A a.val n = Option.some C → LocallyOfFiniteType (a.val.family.powers.q n ≫ a.val.family.t) ∧
        C.chart ≫ (a.val.family.powers.q n ≫ a.val.family.t) =
          Spec.map (CommRingCat.ofHom (algebraMap K C.R)))

theorem firstVojtaGlobal (machine : Nat.Partrec.Code)
    (impl : Implements machine solver) (a : Subtype (generated root (rebuilt A))) {n r : ℕ}
    (h : (D r).dominates a.val n) (ha : ComplexPromised a.val)
    (presentSome : (A a.val n).isSome = true) (solve : Query K Empty → Bool)
    (correct : ∀ q, solve q = true ↔ Atlas.Query.holds id q (Empty.elim : Empty → Ω)) :
    let gen := rebuiltSearchDisc root A solver D ext ref refs large compatible
    let target := fun (b : Subtype (generated root (rebuilt A))) (m : ℕ) (E : SeedAtlas b.val m) =>
      runCandidate machine (planInput (gen b m E)) (compilePlan E (gen b m E))
    ∃ C : SeedAtlas a.val n, A a.val n = some C ∧
    ∃ v : ℕ, ∃ req out q k,
      gen a n C (Encodable.encode (r,v)) = some req ∧
      out ∈ solver (requestPayload req) ∧ readPlan C req.1 out = some q ∧
      target a n C k = some q ∧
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
  intro gen target
  obtain ⟨C,present⟩ := Option.isSome_iff_exists.mp presentSome
  letI := (compatible a n C present).1
  obtain ⟨v,req,out,q,_,genLocal,ho,read,_,Z,closed,ne,holds,i,ok,sub,step⟩ :=
    (D r).firstVojtaProjection C (compatible a n C present).2 ext large ref refs machine impl h ha
  have globalHit : gen a n C (Encodable.encode (r,v)) = some req := by
    unfold gen rebuiltSearchDisc
    rw [onSeed_eq present]
    simp only [Encodable.encodek, Option.bind_some]
    exact genLocal
  obtain ⟨k,hk⟩ := (planCandidate_exact C machine solver impl (gen a n C) q).mpr
    ⟨_,req,out,globalHit,ho,read⟩
  refine ⟨C,present,v,req,out,q,k,globalHit,ho,read,hk,Z,closed,ne,holds,i,?_,ok,sub,step⟩
  apply Bool.and_eq_true_iff.mpr
  refine ⟨by simpa only [atlasTest,present] using ok,?_⟩
  apply (rebuiltCheck_iff root A solve target large correct a n C present
    (a.val.family.powers.q n ≫ a.val.family.t) (compatible a n C present).2 k q hk Zᶜ holds i).mpr
  simpa only [atlasStage,present] using sub

#print axioms firstVojtaGlobal
end Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags

