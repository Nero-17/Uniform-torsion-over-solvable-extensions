import SearchHitPowerJoin
import AtlasEquationGI
import AtlasSourceIrreducible
import SearchCheckedPower
import SearchPowerDecision
import SearchBranchClose
import SearchOccursClose

namespace Q473Plus.Effect.FiniteProof
open CategoryTheory AlgebraicGeometry Payload Payload.GeometricFamily
  Payload.GeometricFamily.Ranked.ChildTags Atlas Atlas.Query Cardinal
attribute [local instance] SeedAtlas.ringR SeedAtlas.domainR SeedAtlas.alg
set_option maxHeartbeats 5500000
set_option synthInstance.maxSize 4500
variable {K : Type} [Field K] [NumberField K] [Encodable K] [DecidableEq K]
  (root : Ranked K) (A : ∀ a : Ranked K, ∀ n, Option (SeedAtlas a n))
  {Ω : Type} [Field Ω] [Algebra K Ω] [Infinite Ω] [IsAlgClosed Ω]
  (α : K) (f : Coeff) (rep : Payload.Represents f α)
  (solvers : primeSolverReference)
  (ι : AlgebraicClosure K →ₐ[K] Ω)
  (empty : ∀ (L : IntermediateField K (AlgebraicClosure K)) [NumberField L]
    {X : Scheme.{0}} (π : X ⟶ Spec (CommRingCat.of L)), emptyLogReference π)
  (ext : NormalizedExtension) (prime : Atlas.Query.SimmonsTowsner Ω)
  (refs : SchemeCitations) (big : ℵ₀ < #Ω)
  (compatible : ∀ a : Subtype (generated root (rebuilt A)), ∀ n (C : SeedAtlas a.val n),
    A a.val n = Option.some C → LocallyOfFiniteType (a.val.family.powers.q n ≫ a.val.family.t) ∧
      C.chart ≫ (a.val.family.powers.q n ≫ a.val.family.t) =
        Spec.map (CommRingCat.ofHom (algebraMap K C.R)))

include ι empty ext prime refs big compatible in
theorem searchHitPowerExtract [Algebra K ℂ]
    (ref : SimmonsTowsner (AlgebraicClosure K))
    (good : root.family.FibreAt ℂ)
    {r p : BranchPath → ℕ}
    (rows : ∀ x : BranchPath, Query K (Fin (r x) ⊕ Fin (p x)))
    (enabled : BranchPath → Bool)
    (coords : ∀ x, enabled x = true →
      ∀ m : ℕ, postOccurs (pathFamily root A) x m →
      ∃ (z : Fin (p x) → Ω) (v : Fin m → Fin (r x) → Ω), Function.Injective v ∧
        ∀ i, Atlas.Query.holds id (rows x) (Sum.elim (v i) z))
    (chart : ∀ a : Subtype (generated root (rebuilt A)), ∀ n,
      CheckedGraphAt a.val n → (A a.val n).isSome = true)
    (degree : BranchPath → ℕ)
    (zero : ∀ x, atlasLive root A x → degree x = 0 →
      enabled x = true ∧ ∃ d, Atlas.Query.holds id (fibreLeaf (1 : K) (rows x) d)
        (Empty.elim : Empty → Ω))
    (positive : ∀ x, atlasLive root A x → 0 < degree x →
      HitPowerData (pathFamily root A x) ∧
      GeometricallyIrreducible (pathFamily root A x).family.t ∧
      GeometricallyIntegral (pathFamily root A x).family.π ∧
      Smooth (pathFamily root A x).family.π) :
    ∃ D : ℕ → AtlasFieldDisc K Ω (uniformLogMachine (uniformLogReference_of_prime solvers)).solver,
    let arithmetic := uniformLogMachine (uniformLogReference_of_prime solvers)
    let gen := rebuiltSearchDisc root A arithmetic.solver D ext prime refs big compatible
    let machine := arithmetic.code
    let gate := candidateGate root A (fieldDecision decideAtlas α f rep) machine
      (fun a n C => planInput (gen a n C)) (fun a n C => compilePlan C (gen a n C))
    ∀ (runLeaf : BranchPath → ℕ → Bool) (runGate : BranchPath → ℕ → ℕ → ℕ → Bool),
      (∀ x d, runLeaf x d =
        occursPathLeaf (1 : K) (fieldDecision decideAtlas α f rep) rows enabled x d) →
      (∀ x n i v, runGate x n i v = gate x n i v) →
      ∃ out : List ℕ × ℕ,
        ([], out.2) ∈ post (parseCode (pathVerify runLeaf runGate)) out.1 [] ∧
        Degree.familyBound root.family out.2 := by
  refine searchCheckedExtractPower root A α f rep solvers ι empty ext prime refs big compatible
    good rows enabled coords chart degree zero ?_
  intro x hx hp
  obtain ⟨data,gi,integral,smooth⟩ := positive x hx hp
  apply data.checked ref
  · intro n L _
    exact sourceIrreducible (pathFamily root A x) n L
  · intro b L _ _ _ _ H β field repr ticket pass
    exact equationGI H β field repr ref ticket pass
#print axioms searchHitPowerExtract
end Q473Plus.Effect.FiniteProof
