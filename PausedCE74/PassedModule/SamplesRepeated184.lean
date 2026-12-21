import SamplesVojtaRaw179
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
open Leaf19 Extend19
open scoped Classical
include ι empty ext prime refs big in
theorem sampleRepeated184 [Algebra K ℂ]
    (ref : SimmonsTowsner (AlgebraicClosure K))
    (good : root.family.FibreAt ℂ)
    {r p n : BranchPath → ℕ}
    (enc : ℕ → K)
    (E : ∀ x, Fin (n x) → List (EquationCode (Fin (p x) ⊕ Fin (r x))))
    (g : ∀ x, Fin (n x) → EquationCode (Fin (p x) ⊕ Fin (r x)))
    (enabled : BranchPath → Bool)
    (degree : BranchPath → ℕ)
    (charts : ∀ x, enabled x = true →
      let a := pathFamily root vojtaSeed x
      ∀ b, a.family.valid b →
        ∃ (z : Fin (p x) → K) (y : a.family.points b → Fin (r x) → K),
          Function.Injective y ∧ ∀ i, ∃ j,
            (∀ q ∈ (E x j).map (decodeEquation enc), MvPolynomial.eval (Sum.elim z (y i)) q = 0) ∧
            MvPolynomial.eval (Sum.elim z (y i)) (decodeEquation enc (g x j)) ≠ 0)
    (dim : ∀ x, enabled x = true → degree x = 0 → ∀ j, ∀ z : Fin (p x) → Ω,
      Ring.KrullDimLE 0 (MvPolynomial (Option (Fin (r x))) Ω ⧸ Ideal.span
        (fibre_equations ((E x j).map (decodeEquation enc)) (decodeEquation enc (g x j)) z)))
    (zero : ∀ x, atlasLive root vojtaSeed x → degree x = 0 → enabled x = true)
    (positive : ∀ x, atlasLive root vojtaSeed x → 0 < degree x →
      let a := pathFamily root vojtaSeed x
      CertifiedPowerInput a ∧ Payload.GeometricFamily.Ranked.AtlasLocal a ∧ IsIntegral a.family.B ∧ Smooth a.family.t ∧
      (∃ b, a.family.valid b) ∧ GeometricallyIntegral a.family.π ∧ Smooth a.family.π ∧
      0 < a.r ∧ 0 < a.d ∧ topologicalKrullDim a.family.B ≤ a.d.pred ∧
      ∀ b, topologicalKrullDim ↥(a.family.π ⁻¹' {b}) < a.r) :
    let rows := fun x => rawUnion178 enc (E x) (g x)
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
      (∀ j : ℕ, Nonempty (Fin j → a.family.points b) ↔ j = 0 ∨ 0 < m) ∧
      (∀ j : ℕ, ∀ u : Fin j → a.family.points b, ∀ i k,
        (e.symm (u i)).val = (e.symm (u k)).val ↔ u i = u k) ∧
      (∀ j : Fin n, ∀ u : Fin j.val → a.family.points b,
        a.family.powers.good s.V e.toEmbedding (List.ofFn (fun t => (e.symm (u t)).val)).reverse →
        ((Finset.range m).filter (fun y => ¬ a.family.powers.good s.V e.toEmbedding
          ((List.ofFn (fun t => (e.symm (u t)).val) ++ [y]).reverse))).card ≤ cost (Option.some j)) ∧
      (Finset.univ.sup (fun j : Fin n => cost (Option.some j)) < m →
        ¬ a.family.powers.good s.V e.toEmbedding [] ∧
        (a.family.powers.basePart s.V).valid b ∧ m ≤ cost none ∧
        (∀ j ≤ n, ∀ y : a.family.points b,
          ¬ a.family.powers.good s.V e.toEmbedding
            (List.replicate j (e.symm y).val)) ∧
        ∀ j ≤ n, ∀ u : Fin j → a.family.points b,
          ¬ a.family.powers.good s.V e.toEmbedding
            (List.ofFn (fun t => (e.symm (u t)).val)).reverse) := by
  obtain ⟨D,run⟩ := sampleVojtaRaw179 root α f rep solvers ι empty ext prime refs big ref good
    enc E g enabled degree charts dim zero positive
  refine ⟨D,?_⟩
  intro arithmetic gen machine gate leaf x hx
  rcases run x hx with stop | ⟨n,i,v,pass,halt,all⟩
  · exact .inl stop
  refine .inr ⟨n,i,v,pass,?_⟩
  intro a s
  refine ⟨halt,?_⟩
  intro cost b hb
  obtain ⟨m,e,cap,step,down⟩ := all b hb
  refine ⟨m,e,cap,?_,?_,step,?_⟩
  · intro j
    constructor
    · rintro ⟨u⟩
      rcases Nat.eq_zero_or_pos j with hj | hj
      · exact .inl hj
      · exact .inr (lt_of_le_of_lt (Nat.zero_le _) (e.symm (u ⟨0,hj⟩)).isLt)
    · rintro (rfl | hm)
      · exact ⟨Fin.elim0⟩
      · exact ⟨fun _ => e ⟨0,hm⟩⟩
  · intro j u i k
    exact ⟨fun h => e.symm.injective (Fin.ext h),
      fun h => congrArg (fun y => (e.symm y).val) h⟩
  intro large
  obtain ⟨empty,valid,base,blocked⟩ := down large
  refine ⟨empty,valid,base,?_,blocked⟩
  intro j hj y
  have repEq : List.ofFn (fun _ : Fin j => (e.symm y).val) =
      List.replicate j (e.symm y).val := by
    apply List.ext_getElem
    · simp
    · intro i hi hi'
      simp
  have h := blocked j hj (fun _ => y)
  rw [repEq,List.reverse_replicate] at h
  exact h

#print axioms sampleRepeated184
end Q473Plus.Effect.FiniteProof
