import AtlasVojta20Seed
import CommonCertifiedFamily
import SearchLeaf19Geometric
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
  (root : Ranked K)
  {Ω : Type} [Field Ω] [Algebra K Ω] [Infinite Ω] [IsAlgClosed Ω]
  (α : K) (f : Coeff) (rep : Payload.Represents f α)
  (solvers : primeSolverReference)
  (ι : AlgebraicClosure K →ₐ[K] Ω)
  (empty : ∀ (L : IntermediateField K (AlgebraicClosure K)) [NumberField L]
    {X : Scheme.{0}} (π : X ⟶ Spec (CommRingCat.of L)), emptyLogReference π)
  (ext : NormalizedExtension) (prime : Atlas.Query.SimmonsTowsner Ω)
  (refs : SchemeCitations) (big : ℵ₀ < #Ω)
open scoped Classical
include ι empty ext prime refs big in
theorem sampleVojta162 [Algebra K ℂ]
    (ref : SimmonsTowsner (AlgebraicClosure K))
    (good : root.family.FibreAt ℂ)
    {r p : BranchPath → ℕ}
    (rows : ∀ x : BranchPath, Query K (Fin (r x) ⊕ Fin (p x)))
    (enabled : BranchPath → Bool)
    (degree : BranchPath → ℕ)
    (coords : ∀ x, enabled x = true →
      let a := pathFamily root vojtaSeed x
      ∀ b, a.family.valid b →
        ∃ (z : Fin (p x) → Ω) (v : a.family.points b → Fin (r x) → Ω),
          Function.Injective v ∧ ∀ y, Atlas.Query.holds id (rows x) (Sum.elim (v y) z))
    (zero : ∀ x, atlasLive root vojtaSeed x → degree x = 0 →
      enabled x = true ∧ ∀ z : Fin (p x) → Ω,
        Finite {v : Fin (r x) → Ω // Atlas.Query.holds id (rows x) (Sum.elim v z)})
    (positive : ∀ x, atlasLive root vojtaSeed x → 0 < degree x →
      let a := pathFamily root vojtaSeed x
      CertifiedPowerInput a ∧ Payload.GeometricFamily.Ranked.AtlasLocal a ∧ IsIntegral a.family.B ∧ Smooth a.family.t ∧
      (∃ b, a.family.valid b) ∧ GeometricallyIntegral a.family.π ∧ Smooth a.family.π ∧
      0 < a.r ∧ 0 < a.d ∧ topologicalKrullDim a.family.B ≤ a.d.pred ∧
      ∀ b, topologicalKrullDim ↥(a.family.π ⁻¹' {b}) < a.r) :
    let compatible := fun (a : Subtype (generated root (rebuilt vojtaSeed))) =>
      vojtaSeed_compatible a.val
    ∃ D : ℕ → AtlasFieldDisc K Ω (uniformLogMachine (uniformLogReference_of_prime solvers)).solver,
    let arithmetic := uniformLogMachine (uniformLogReference_of_prime solvers)
    let gen := rebuiltSearchDisc root vojtaSeed arithmetic.solver D ext prime refs big compatible
    let machine := arithmetic.code
    let gate := candidateGate root vojtaSeed (fieldDecision decideAtlas α f rep) machine
      (fun a n C => planInput (gen a n C)) (fun a n C => compilePlan C (gen a n C))
    let leaf := occursPathLeaf (1 : K) (fieldDecision decideAtlas α f rep) rows enabled
    ∀ x, atlasLive root vojtaSeed x →
    (∃ d, leaf x d = true) ∨
    ∃ n i v, gate x n i v = true ∧
      let a := pathFamily root vojtaSeed x
      let s := atlasStage vojtaSeed a n i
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
  let compatible := fun (a : Subtype (generated root (rebuilt vojtaSeed))) =>
    vojtaSeed_compatible a.val
  have small := occursPathLeaf_small (K := K) (R := K) (k := K) (Ω := Ω) (r := r) (p := p)
    root vojtaSeed (id : K → K) (1 : K) rfl (fieldDecision decideAtlas α f rep) correct rows enabled
    (by
      rintro x hx m ⟨b,hb,⟨q⟩⟩
      obtain ⟨z,v,inj,sat⟩ := coords x hx b hb
      exact ⟨z,fun i => v (q i),inj.comp q.injective,fun i => sat (q i)⟩)
  have branch : ∀ x, atlasLive root vojtaSeed x → (∃ d, leaf x d = true) ∨
      let a := pathTag root vojtaSeed x
      ∃ (n : ℕ) (C : SeedAtlas a.val n), vojtaSeed a.val n = Option.some C ∧
        ∃ L, (subfieldAtlas solvers ι empty L).dominates a.val n := by
    intro x hx
    rcases Nat.eq_zero_or_pos (degree x) with hz | hp
    · obtain ⟨he,finite⟩ := zero x hx hz
      obtain ⟨d,hd⟩ := Leaf19.geometric_leaf (rows x) finite _ correct
      exact .inl ⟨d,Bool.and_eq_true_iff.mpr ⟨he,hd⟩⟩
    obtain ⟨cert,loc,ib,sb,valid,gi,sm,hr,hd,dim,bd⟩ := positive x hx hp
    let a := pathFamily root vojtaSeed x
    haveI := validPointIntegral a valid refs
    have checked : ∃ n, CheckedGraphAt a n := by
      apply (cert.hit refs ref).checked ref
      · intro n L _
        exact sourceIrreducible a n L
      · intro b L _ _ _ _ H β field repr ticket pass
        exact equationGI H β field repr ref ticket pass
    obtain ⟨n,hg⟩ := checked
    have hc := vojtaSeed_active a loc hr hd dim bd n
    cases eq : vojtaSeed a n with
    | none => simp [eq] at hc
    | some C => exact .inr ⟨n,C,eq,checkedGraphAt_dominates solvers ι empty prime hg⟩
  obtain ⟨D,all⟩ := enumerate_subfields K
  let E := fun i => powerSubfieldAtlas solvers ι empty (D i)
  refine ⟨E,primeSamplesDisc156 root vojtaSeed (fieldDecision decideAtlas α f rep) solvers E ext prime
    refs big compatible leaf correct good small ?_⟩
  intro x hx
  rcases branch x hx with hl | ⟨n,C,h,L,dom⟩
  · exact .inl hl
  obtain ⟨i,hi⟩ := all L
  refine .inr ⟨n,C,h,i,?_⟩
  unfold E
  rw [hi]
  exact (powerSubfieldAtlas_dominates solvers ι empty L _ _).mpr dom

#print axioms sampleVojta162
end Q473Plus.Effect.FiniteProof



