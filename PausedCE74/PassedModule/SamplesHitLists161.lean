import SamplesHitPower160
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
theorem sampleHitLists161 [Algebra K ℂ]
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
        ∀ bad : Finset (a.family.points b),
          (∀ y ∈ bad, ¬ a.family.powers.good s.V e.toEmbedding
            ((List.ofFn (fun t => (e.symm (u t)).val) ++ [(e.symm y).val]).reverse)) →
          bad.card ≤ cost (Option.some j)) ∧
      (Finset.univ.sup (fun j : Fin n => cost (Option.some j)) < m →
        (a.family.powers.basePart s.V).valid b ∧ m ≤ cost none ∧
        ∀ xs : List (a.family.points b), xs.length ≤ n →
          ¬ a.family.powers.good s.V e.toEmbedding (xs.map (fun y => (e.symm y).val))) := by
  obtain ⟨D,run⟩ := sampleHitPower160 root A α f rep solvers ι empty ext prime refs big compatible
    ref good rows enabled coords chart degree zero positive
  refine ⟨D,?_⟩
  intro arithmetic gen machine gate leaf x hx
  rcases run x hx with stop | ⟨n,i,v,pass,halt,all⟩
  · exact .inl stop
  refine .inr ⟨n,i,v,pass,?_⟩
  intro a s
  refine ⟨halt,?_⟩
  intro cost b hb
  obtain ⟨m,e,cap,step,down⟩ := all b hb
  refine ⟨m,e,cap,?_,?_⟩
  · intro j u live bad failed
    have inj : Function.Injective (fun y : a.family.points b => (e.symm y).val) :=
      fun _ _ h => e.symm.injective (Fin.ext h)
    rw [← Finset.card_image_of_injective bad inj]
    apply le_trans _ (step j u live)
    apply Finset.card_le_card
    intro y hy
    obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp hy
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (e.symm z).isLt,failed z hz⟩
  intro large
  obtain ⟨_,valid,base,blocked⟩ := down large
  refine ⟨valid,base,?_⟩
  intro xs len
  have h := blocked xs.reverse.length (by simpa using len) xs.reverse.get
  have he : List.ofFn (fun t => (e.symm (xs.reverse.get t)).val) =
      xs.reverse.map (fun y => (e.symm y).val) := by
    have eq := congrArg (List.map (fun y => (e.symm y).val)) (List.ofFn_get xs.reverse)
    rw [List.map_ofFn] at eq
    exact eq
  rw [he, List.map_reverse, List.reverse_reverse] at h
  exact h

#print axioms sampleHitLists161
end Q473Plus.Effect.FiniteProof

