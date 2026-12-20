import AtlasSeed22Safe
import AtlasVojta20Actual
import SearchHitPowerJoin
import AtlasEquationGI
import AtlasSourceIrreducible
namespace Q473Plus.Effect.FiniteProof
open NumberField CategoryTheory AlgebraicGeometry Payload Payload.GeometricFamily
  Payload.GeometricFamily.Ranked Payload.GeometricFamily.Ranked.ChildTags Atlas Cardinal
attribute [local instance] SeedAtlas.ringR SeedAtlas.domainR SeedAtlas.alg
set_option maxHeartbeats 5500000
set_option synthInstance.maxSize 5200
variable {K Ω : Type} [Field K] [NumberField K] [Encodable K] [DecidableEq K]
    [Field Ω] [Algebra K Ω] [IsAlgClosed Ω] [Infinite Ω]
    (root : Ranked K) (solvers : primeSolverReference)
    (ι : AlgebraicClosure K →ₐ[K] Ω)
    (empty : ∀ (L : IntermediateField K (AlgebraicClosure K)) [NumberField L]
      {X : Scheme.{0}} (π : X ⟶ Spec (CommRingCat.of L)), emptyLogReference π)
    (ext : NormalizedExtension) (large : ℵ₀ < #Ω)
    (ref : Atlas.Query.SimmonsTowsner Ω) (refs : SchemeCitations)

include root solvers ι empty ext large ref refs in
theorem firstVojtaRunCut22 [Algebra K ℂ] (absRef : Atlas.Query.SimmonsTowsner (AlgebraicClosure K)) :
    ∃ fields : ℕ → {L : IntermediateField K (AlgebraicClosure K) // FiniteDimensional K L},
    Function.Surjective fields ∧
    ∀ (a : Subtype (generated root (rebuilt vojtaSeed)))
    (data : HitPowerData a.val) [GeometricallyIrreducible a.val.family.t] (ha : AtlasLocal a.val)
    [IsIntegral a.val.family.B] [GeometricallyIntegral a.val.family.π] [Smooth a.val.family.π]
    (hr : 0 < a.val.r) (hd : 0 < a.val.d)
    (dim : topologicalKrullDim a.val.family.B ≤ a.val.d.pred)
    (bd : ∀ b, topologicalKrullDim ↥(a.val.family.π ⁻¹' {b}) < a.val.r)
    (α : K) (field : Coeff) (rep : Payload.Represents field α),
    ∃ n, CheckedGraphAt a.val n ∧
    let arithmetic := uniformLogMachine (uniformLogReference_of_prime solvers)
    let solver := arithmetic.solver
    let machine := arithmetic.code
    let D := fun i => powerSubfieldAtlas solvers ι empty (fields i)
    let solve := fieldDecision decideAtlas α field rep
    ∃ r : ℕ, (D r).dominates a.val n ∧
    let compatible := fun (b : Subtype (generated root (rebuilt vojtaSeed))) =>
      vojtaSeed_compatible b.val
    let gen := rebuiltSearchDisc root vojtaSeed solver D ext ref refs large compatible
    let target := fun (b : Subtype (generated root (rebuilt vojtaSeed))) (m : ℕ) (E : SeedAtlas b.val m) =>
      runCandidate machine (planInput (gen b m E)) (compilePlan E (gen b m E))
    ∃ C : SeedAtlas a.val n, vojtaSeed a.val n = some C ∧ scannedSeedTable C (fields r) ∧
    ∃ v : ℕ, ∃ req out q k,
      gen a n C (Encodable.encode (r,v)) = some req ∧
      out ∈ solver (requestPayload req) ∧ readPlan C req.1 out = some q ∧
      target a n C k = some q ∧
      runCut C machine (gen a n C) k = some ⟨C.m,.both (patchBase C.E) q⟩ ∧
      validPlanQuery C Ω q ∧
      (∀ j m p, runCut C machine (gen a n C) j = some ⟨m,p⟩ →
        ∀ x : Fin m → K, ¬ Atlas.Query.holds id p (algebraMap K (AlgebraicClosure K) ∘ x)) ∧
      ∃ Z : Set ↥(a.val.family.powers.W n), IsClosed Z ∧ Zᶜ.Nonempty ∧
        (∀ (y : Fin C.m → Ω) z, chartPoint C y z → (Atlas.Query.holds id q y ↔ z ∉ Z)) ∧
        ∃ i, rebuiltTrial root vojtaSeed (rebuiltCheck root vojtaSeed solve target) a n i k = true ∧ seedValid C.x C.E C.rel i = true ∧
          let s := seedStage a.val n C.D C.chart C.x i
          s.V n ⊆ Zᶜ ∧ ∃ valid : s.Valid,
            let child : Option (Fin n) → Subtype (@ComplexPromised K _) := fun j =>
              ⟨(s.realizedBranch valid j).val,s.branchComplex valid ha.good j⟩
            let c := Candidate.projection n (child none) (fun j => child (some j))
            realizedStep ComplexPromised ⟨a.val,ha.good⟩ c ∧
              Candidate.decreases (measure ComplexPromised) ⟨a.val,ha.good⟩ c = true := by
  obtain ⟨fields,onto,steps⟩ := firstVojtaActual root solvers ι empty ext large ref refs absRef
  refine ⟨fields,onto,?_⟩
  intro a data irr ha ib gi sm hr hd dim bd α field rep
  obtain ⟨n,checked,r,dom,C,present,table,v,req,out,q,k,hg,ho,hread,hk,rest⟩ :=
    steps a data ha hr hd dim bd α field rep
  refine ⟨n,checked,?_⟩
  intro arithmetic solver machine D solve
  refine ⟨r,dom,?_⟩
  intro compatible gen target
  have safe := rebuiltDiscPlanSafe22 root vojtaSeed D ext large ref refs compatible a C present
  obtain ⟨cut,valid,avoid⟩ := sameRunCut22 C machine arithmetic.implements (gen a n C) safe k q hk
  exact ⟨C,present,table,v,req,out,q,k,hg,ho,hread,hk,cut,valid,avoid,rest⟩
#print axioms firstVojtaRunCut22
end Q473Plus.Effect.FiniteProof
