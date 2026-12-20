import AtlasVojta20Global
import AtlasVojta20Seed
namespace Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags
open TensorProduct NumberField CategoryTheory CategoryTheory.Limits AlgebraicGeometry Atlas Cardinal
attribute [local instance] SeedAtlas.ringR SeedAtlas.domainR SeedAtlas.alg
set_option maxHeartbeats 3800000
set_option synthInstance.maxSize 4500
variable {K Ω : Type} [Field K] [CharZero K] [Encodable K] [DecidableEq K]
    [Field Ω] [Algebra K Ω] [IsAlgClosed Ω] (solver : Input × ℤ →. Cut)
variable {solver} [Countable K] [Infinite Ω]
    (root : Ranked K)
    (D : ℕ → AtlasFieldDisc K Ω solver)
    (ext : NormalizedExtension) (large : ℵ₀ < #Ω)
    (ref : Atlas.Query.SimmonsTowsner Ω) (refs : SchemeCitations)
theorem firstVojtaActive (machine : Nat.Partrec.Code)
    (impl : Implements machine solver) (a : Subtype (generated root (rebuilt vojtaSeed))) {n r : ℕ}
    (h : (D r).dominates a.val n) (ha : AtlasLocal a.val)
    [IsIntegral a.val.family.B] [GeometricallyIntegral a.val.family.π] [Smooth a.val.family.π]
    (hr : 0 < a.val.r) (hd : 0 < a.val.d)
    (dim : topologicalKrullDim a.val.family.B ≤ a.val.d.pred)
    (bd : ∀ b, topologicalKrullDim ↥(a.val.family.π ⁻¹' {b}) < a.val.r)
    (solve : Query K Empty → Bool)
    (correct : ∀ q, solve q = true ↔ Atlas.Query.holds id q (Empty.elim : Empty → Ω)) :
    let compatible := fun (b : Subtype (generated root (rebuilt vojtaSeed))) =>
      vojtaSeed_compatible b.val
    let gen := rebuiltSearchDisc root vojtaSeed solver D ext ref refs large compatible
    let target := fun (b : Subtype (generated root (rebuilt vojtaSeed))) (m : ℕ) (E : SeedAtlas b.val m) =>
      runCandidate machine (planInput (gen b m E)) (compilePlan E (gen b m E))
    ∃ C : SeedAtlas a.val n, vojtaSeed a.val n = some C ∧
    ∃ v : ℕ, ∃ req out q k,
      gen a n C (Encodable.encode (r,v)) = some req ∧
      out ∈ solver (requestPayload req) ∧ readPlan C req.1 out = some q ∧
      target a n C k = some q ∧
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
  intro compatible
  exact firstVojtaGlobal root vojtaSeed D ext large ref refs compatible machine impl a h ha.good
    (vojtaSeed_active a.val ha hr hd dim bd n) solve correct
#print axioms firstVojtaActive
end Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags
