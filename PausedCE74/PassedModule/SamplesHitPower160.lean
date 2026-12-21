import SamplesPrimeDisc156
import SearchBaseGI
import SearchHitPowerExtract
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

open scoped Classical
include ι empty ext prime refs big compatible in
theorem sampleHitPower160 [Algebra K ℂ]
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
      IsIntegral (pathFamily root A x).family.B ∧
      Smooth (pathFamily root A x).family.t ∧
      (∃ b, (pathFamily root A x).family.valid b) ∧
      GeometricallyIntegral (pathFamily root A x).family.π ∧
      Smooth (pathFamily root A x).family.π) :
    ∃ D : ℕ → AtlasFieldDisc K Ω (uniformLogMachine (uniformLogReference_of_prime solvers)).solver,
    let arithmetic := uniformLogMachine (uniformLogReference_of_prime solvers)
    let gen := rebuiltSearchDisc root A arithmetic.solver D ext prime refs big compatible
    let machine := arithmetic.code
    let gate := candidateGate root A (fieldDecision decideAtlas α f rep) machine
      (fun a n C => planInput (gen a n C)) (fun a n C => compilePlan C (gen a n C))
    let leaf := occursPathLeaf (1 : K) (fieldDecision decideAtlas α f rep) rows enabled
    ∀ x, atlasLive root A x →
    (∃ d, leaf x d = true) ∨
    ∃ n i v, gate x n i v = true ∧
      let a := pathFamily root A x
      let s := atlasStage A a n i
      ∃ halt : ∀ z : Option (Fin n), CanPost (parseCode (pathVerify leaf gate)) (descendPath x n i z),
        let cost := fun z => postBound (parseCode (pathVerify leaf gate)) (descendPath x n i z) (halt z)
        ∀ b, a.family.valid b →
    ∃ m : ℕ, ∃ e : Fin m ≃ a.family.points b,
      m ≤ max (cost none) (Finset.univ.sup (fun j : Fin n => cost (Option.some j))) ∧
      (∀ j : Fin n, ∀ u : Fin j.val → a.family.points b,
        a.family.powers.good s.V e.toEmbedding (List.ofFn (fun t => (e.symm (u t)).val)).reverse →
        ((Finset.range m).filter (fun y => ¬ a.family.powers.good s.V e.toEmbedding
          ((List.ofFn (fun t => (e.symm (u t)).val) ++ [y]).reverse))).card ≤ cost (Option.some j)) ∧
      (Finset.univ.sup (fun j : Fin n => cost (Option.some j)) < m →
        ¬ a.family.powers.good s.V e.toEmbedding [] ∧
        (a.family.powers.basePart s.V).valid b ∧ m ≤ cost none ∧
        ∀ j ≤ n, ∀ u : Fin j → a.family.points b,
          ¬ a.family.powers.good s.V e.toEmbedding
            (List.ofFn (fun t => (e.symm (u t)).val)).reverse) := by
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
  have checked : ∀ x, atlasLive root A x → 0 < degree x →
      ∃ n, CheckedGraphAt (pathFamily root A x) n := by
    intro x hx hp
    obtain ⟨data,integralBase,smoothBase,valid,integral,smooth⟩ := positive x hx hp
    haveI := validPointIntegral (pathFamily root A x) valid refs
    apply data.checked ref
    · intro n L _
      exact sourceIrreducible (pathFamily root A x) n L
    · intro b L _ _ _ _ H β field repr ticket pass
      exact equationGI H β field repr ref ticket pass
  have branch := searchBranchClose solvers ι empty prime root A leaf chart degree hit checked
  obtain ⟨D,all⟩ := enumerate_subfields K
  let E := fun i => powerSubfieldAtlas solvers ι empty (D i)
  refine ⟨E,primeSamplesDisc156 root A (fieldDecision decideAtlas α f rep) solvers E ext prime
    refs big compatible leaf correct good small ?_⟩
  intro x hx
  rcases branch x hx with hl | ⟨n,C,h,L,dom⟩
  · exact .inl hl
  obtain ⟨i,hi⟩ := all L
  refine .inr ⟨n,C,h,i,?_⟩
  unfold E
  rw [hi]
  exact (powerSubfieldAtlas_dominates solvers ι empty L _ _).mpr dom

#print axioms sampleHitPower160
end Q473Plus.Effect.FiniteProof
