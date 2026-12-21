import SamplesInverse163
import SamplesVojta162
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
theorem sampleVojtaInverse164 [Algebra K ℂ]
    (ref : SimmonsTowsner (AlgebraicClosure K))
    (good : root.family.FibreAt ℂ)
    {r p : BranchPath → ℕ}
    (rows : ∀ x : BranchPath, Query K (Fin (r x) ⊕ Fin (p x)))
    (enabled : BranchPath → Bool)
    (degree : BranchPath → ℕ)
    (charts : ∀ x, enabled x = true →
      let a := pathFamily root vojtaSeed x
      ∃ (l s n : ℕ) (e : (Fin l ⊕ Fin s) ≃ Fin (r x))
        (den : (Fin (p x) → Ω) → (Fin l → Ω) → Fin s → Ω)
        (P : Fin n → (Fin (p x) → Ω) → (Fin l → Ω) → Prop),
        (∀ (z : Fin (p x) → Ω) (v : Fin (r x) → Ω),
          Atlas.Query.holds id (rows x) (Sum.elim v z) ↔
          (∀ j, den z (fun i => v (e (.inl i))) j * v (e (.inr j)) = 1) ∧
          ∃ j, P j z (fun i => v (e (.inl i)))) ∧
        (∀ b, a.family.valid b →
          ∃ (z : Fin (p x) → Ω) (y : a.family.points b → Fin l → Ω),
            Function.Injective y ∧ (∀ i, ∃ j, P j z (y i)) ∧ ∀ i j, den z (y i) j ≠ 0) ∧
        (degree x = 0 → ∀ j z, Finite {y // P j z y}))
    (zero : ∀ x, atlasLive root vojtaSeed x → degree x = 0 → enabled x = true)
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
  refine sampleVojta162 root α f rep solvers ι empty ext prime refs big ref good rows enabled
    degree ?_ ?_ positive
  · intro x hx a b hb
    obtain ⟨l,s,n,e,den,P,eq,raw,_⟩ := charts x hx
    obtain ⟨z,y,inj,mem,nz⟩ := raw b hb
    exact Leaf19.inversePointRows163 (rows x) e den P
      (fun z v inv hs => (eq z v).mpr ⟨inv,hs⟩) z y inj mem nz
  · intro x hx hz
    have he := zero x hx hz
    obtain ⟨l,s,n,e,den,P,eq,_,finite⟩ := charts x he
    exact ⟨he,Leaf19.inverseFiniteRows163 (rows x) e den P
      (fun z v => (eq z v).mp) (finite hz)⟩

#print axioms sampleVojtaInverse164
end Q473Plus.Effect.FiniteProof

