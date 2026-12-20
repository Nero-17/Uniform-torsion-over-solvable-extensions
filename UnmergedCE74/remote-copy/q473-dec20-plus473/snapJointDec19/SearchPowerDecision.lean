import SearchPowerScheduleEnd
import SearchHaltExtract
namespace Q473Plus.Effect.FiniteProof
open CategoryTheory AlgebraicGeometry Payload Payload.GeometricFamily
  Payload.GeometricFamily.Ranked.ChildTags Atlas Atlas.Query Cardinal
attribute [local instance] SeedAtlas.ringR SeedAtlas.domainR SeedAtlas.alg
set_option maxHeartbeats 3500000
set_option synthInstance.maxSize 3000
variable {K : Type} [Field K] [NumberField K] [Encodable K] [DecidableEq K]
  (root : Ranked K) (A : ∀ a : Ranked K, ∀ n, Option (SeedAtlas a n))

variable {Ω : Type} [Field Ω] [Algebra K Ω] [Infinite Ω] [IsAlgClosed Ω]
  (α : K) (f : Coeff) (rep : Payload.Represents f α)
  (solvers : primeSolverReference)

  (ι : AlgebraicClosure K →ₐ[K] Ω)
  (empty : ∀ (L : IntermediateField K (AlgebraicClosure K)) [NumberField L]
    {X : Scheme.{0}} (π : X ⟶ Spec (CommRingCat.of L)), emptyLogReference π) (ext : NormalizedExtension) (prime : Atlas.Query.SimmonsTowsner Ω)
  (refs : SchemeCitations) (big : ℵ₀ < #Ω)
  (compatible : ∀ a : Subtype (generated root (rebuilt A)), ∀ n (C : SeedAtlas a.val n),
    A a.val n = Option.some C → LocallyOfFiniteType (a.val.family.powers.q n ≫ a.val.family.t) ∧
      C.chart ≫ (a.val.family.powers.q n ≫ a.val.family.t) =
        Spec.map (CommRingCat.ofHom (algebraMap K C.R)))
  (leaf : BranchPath → ℕ → Bool)

include ext prime refs big compatible in
theorem decided_finishedPower
    
    (good : root.family.FibreAt ℂ)
    (small : ∀ x d, leaf x d = true → Degree.familyBound (pathFamily root A x).family d)
    (branch : ∀ x, atlasLive root A x → (∃ d, leaf x d = true) ∨
      let a := pathTag root A x
      ∃ (n : ℕ) (C : SeedAtlas a.val n), A a.val n = Option.some C ∧
        ∃ L, (subfieldAtlas solvers ι empty L).dominates a.val n) :
    ∃ D : ℕ → AtlasFieldDisc K Ω (uniformLogMachine (uniformLogReference_of_prime solvers)).solver,
    let arithmetic := uniformLogMachine (uniformLogReference_of_prime solvers)
    let gen := rebuiltSearchDisc root A arithmetic.solver D ext prime refs big compatible
    let machine := arithmetic.code
    let gate := candidateGate root A (fieldDecision decideAtlas α f rep) machine
      (fun a n C => planInput (gen a n C)) (fun a n C => compilePlan C (gen a n C))
    ∃ halt : CanPost (parseCode (pathVerify leaf gate)) [],
      Degree.familyBound root.family (postBound (parseCode (pathVerify leaf gate)) [] halt) := by
  exact scheduled_finishedPower root A (fieldDecision decideAtlas α f rep) solvers ι empty ext
    prime refs big compatible leaf
    (fieldDecision_correct decideAtlas α f rep decideAtlas_correct) good small branch
#print axioms decided_finishedPower
end Q473Plus.Effect.FiniteProof

namespace Q473Plus.Effect.FiniteProof
open CategoryTheory AlgebraicGeometry Payload Payload.GeometricFamily
  Payload.GeometricFamily.Ranked.ChildTags Atlas Atlas.Query Cardinal
attribute [local instance] SeedAtlas.ringR SeedAtlas.domainR SeedAtlas.alg
set_option maxHeartbeats 3500000
set_option synthInstance.maxSize 3000
variable {K : Type} [Field K] [NumberField K] [Encodable K] [DecidableEq K]
  (root : Ranked K) (A : ∀ a : Ranked K, ∀ n, Option (SeedAtlas a n))

variable {Ω : Type} [Field Ω] [Algebra K Ω] [Infinite Ω] [IsAlgClosed Ω]
  (α : K) (f : Coeff) (rep : Payload.Represents f α)
  (solvers : primeSolverReference)

  (ι : AlgebraicClosure K →ₐ[K] Ω)
  (empty : ∀ (L : IntermediateField K (AlgebraicClosure K)) [NumberField L]
    {X : Scheme.{0}} (π : X ⟶ Spec (CommRingCat.of L)), emptyLogReference π) (ext : NormalizedExtension) (prime : Atlas.Query.SimmonsTowsner Ω)
  (refs : SchemeCitations) (big : ℵ₀ < #Ω)
  (compatible : ∀ a : Subtype (generated root (rebuilt A)), ∀ n (C : SeedAtlas a.val n),
    A a.val n = Option.some C → LocallyOfFiniteType (a.val.family.powers.q n ≫ a.val.family.t) ∧
      C.chart ≫ (a.val.family.powers.q n ≫ a.val.family.t) =
        Spec.map (CommRingCat.ofHom (algebraMap K C.R)))
  (leaf : BranchPath → ℕ → Bool)

include ext prime refs big compatible in
theorem decided_extractPower
    
    (good : root.family.FibreAt ℂ)
    (small : ∀ x d, leaf x d = true → Degree.familyBound (pathFamily root A x).family d)
    (branch : ∀ x, atlasLive root A x → (∃ d, leaf x d = true) ∨
      let a := pathTag root A x
      ∃ (n : ℕ) (C : SeedAtlas a.val n), A a.val n = Option.some C ∧
        ∃ L, (subfieldAtlas solvers ι empty L).dominates a.val n) :
    ∃ D : ℕ → AtlasFieldDisc K Ω (uniformLogMachine (uniformLogReference_of_prime solvers)).solver,
    let arithmetic := uniformLogMachine (uniformLogReference_of_prime solvers)
    let gen := rebuiltSearchDisc root A arithmetic.solver D ext prime refs big compatible
    let machine := arithmetic.code
    let gate := candidateGate root A (fieldDecision decideAtlas α f rep) machine
      (fun a n C => planInput (gen a n C)) (fun a n C => compilePlan C (gen a n C))
    ∀ (runLeaf : BranchPath → ℕ → Bool) (runGate : BranchPath → ℕ → ℕ → ℕ → Bool),
      (∀ x d, runLeaf x d = leaf x d) →
      (∀ x n i v, runGate x n i v = gate x n i v) →
      ∃ out : List ℕ × ℕ,
        ([], out.2) ∈ post (parseCode (pathVerify runLeaf runGate)) out.1 [] ∧
        Degree.familyBound root.family out.2 := by
  obtain ⟨D,finished⟩ := decided_finishedPower root A α f rep solvers ι empty ext prime refs big
    compatible leaf good small branch
  refine ⟨D, ?_⟩
  intro arithmetic gen machine gate runLeaf runGate leaf_ok gate_ok
  let result := extractPathBound runLeaf runGate root leaf gate leaf_ok gate_ok finished
  exact ⟨result.val, result.property⟩

#print axioms decided_extractPower
end Q473Plus.Effect.FiniteProof


