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
theorem searchCheckedExtractPower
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
      ∃ n, CheckedGraphAt (pathFamily root A x) n) :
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
  have correct : ∀ q, fieldDecision decideAtlas α f rep q = true ↔
      Atlas.Query.holds id q (Empty.elim : Empty → Ω) :=
    fieldDecision_correct decideAtlas α f rep decideAtlas_correct
  let leaf := occursPathLeaf (1 : K) (fieldDecision decideAtlas α f rep) rows enabled
  have small := occursPathLeaf_small (K := K) (R := K) (k := K) (Ω := Ω) (r := r) (p := p) root A (id : K → K) (1 : K) rfl
    (fieldDecision decideAtlas α f rep) correct rows enabled coords
  have hit : ∀ x, atlasLive root A x → degree x = 0 → ∃ d, leaf x d = true := by
    intro x hx hz
    obtain ⟨he,d,hd⟩ := zero x hx hz
    exact ⟨d,Bool.and_eq_true_iff.mpr ⟨he,(correct _).mpr hd⟩⟩
  exact decided_extractPower root A α f rep solvers ι empty ext prime refs big compatible leaf
    good small (searchBranchClose solvers ι empty prime root A leaf chart degree hit positive)

#print axioms searchCheckedExtractPower
end Q473Plus.Effect.FiniteProof



