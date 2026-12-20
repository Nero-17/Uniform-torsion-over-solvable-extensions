import SearchDecidedExtract
import CommonSubfieldHit

namespace Q473Plus.Effect.FiniteProof
open CategoryTheory.Limits CategoryTheory AlgebraicGeometry Payload Payload.GeometricFamily
  Payload.GeometricFamily.Ranked.ChildTags Atlas Atlas.Query Cardinal
attribute [local instance] SeedAtlas.ringR SeedAtlas.domainR SeedAtlas.alg
set_option maxHeartbeats 3800000
set_option synthInstance.maxSize 4500
variable {K : Type} [Field K] [NumberField K] [Encodable K] [DecidableEq K]

inductive CheckedGraphAt (a : Ranked K) (n : ℕ) : Prop where
  | graph (L : IntermediateField K (AlgebraicClosure K)) [NumberField L]
    [DecidableEq L] [Encodable L] [fin : FiniteDimensional K L]
    {c m b : ℕ} (model : Query K (Fin c)) (z : Fin c → L)
    (H : Fin b → List (Formula L (Fin b))) (i : Fin b)
    (α : L) (field : Coeff) (rep : Payload.Represents field α)
    (ticket : ℕ) (pass : equationAtlasCheck (fieldDecision decideAtlas α field rep) H ticket = true)
    (E : List (Formula K (Fin b ⊕ Fin c))) (w : Formula K (Fin b ⊕ Fin c))
    (F : List (Formula K (Fin m ⊕ Fin c))) (G : Fin b → Formula K (Fin m ⊕ Fin c))
    (accept : fieldDecision decideAtlas α field rep (closeParams z (regularGraph model (basicPatch E w) (vanishes E)
      (vanishes F) (graphEqs G))) = true)
    (same : H i = E.map (specializeGraphParameter z)) (hi : i ∈ liveIndices H)
    [IsReduced (affineEquations (F.map (specializeGraphParameter z)))]
    (j : Spec (CommRingCat.of (affineEquations (F.map (specializeGraphParameter z)))) ⟶ pullback (a.family.powers.q n ≫ a.family.t) (Spec.map (CommRingCat.ofHom (algebraMap K L))))
    [IsOpenImmersion j]
    (sourceBase : j ≫ pullback.snd _ (Spec.map (CommRingCat.ofHom (algebraMap K L))) = Spec.map (CommRingCat.ofHom (algebraMap L (affineEquations (F.map (specializeGraphParameter z))))))
    [Nonempty (Spec (CommRingCat.of (affineEquations (F.map (specializeGraphParameter z)))))]
    [IrreducibleSpace ↥(pullback (a.family.powers.q n ≫ a.family.t) (Spec.map (CommRingCat.ofHom (algebraMap K L))))]
    (geom : GeometricallyIrreducible (equationBase H))
    {dim : ℕ} (hd : 0 < dim) (dimension : topologicalKrullDim (equationTarget H) = dim)
    (general : ∀ [inst : IsIntegral (equationTarget H)], ∃ D, fixedCanonical (equationBase H) D ∧ ratioDimension (equationBase H) D = dim) : CheckedGraphAt a n

variable {Ω : Type} [Field Ω] [Algebra K Ω] [IsAlgClosed Ω]
  (solvers : primeSolverReference) (ι : AlgebraicClosure K →ₐ[K] Ω)
  (empty : ∀ (L : IntermediateField K (AlgebraicClosure K)) [NumberField L]
    {X : Scheme.{0}} (π : X ⟶ Spec (CommRingCat.of L)), emptyLogReference π)
  (prime : Atlas.Query.SimmonsTowsner Ω)

include prime in
theorem checkedGraphAt_dominates {a : Ranked K} {n : ℕ} (h : CheckedGraphAt a n) :
    ∃ L, (subfieldAtlas solvers ι empty L).dominates a n := by
  cases h with
  | @graph L nf de enc fin c m b model z H i α field rep ticket pass E w F G accept same hi red j op sourceBase ne irr geom dim hd dimension general =>
    exact ⟨⟨L,fin⟩, subfield_dominates (a := a) (n := n) L solvers ι empty
      model z H i α field rep prime ticket pass E w F G accept same hi j sourceBase
      geom hd dimension general⟩

include prime in
theorem searchBranchClose
    (root : Ranked K) (A : ∀ a : Ranked K, ∀ n, Option (SeedAtlas a n))
    (leaf : BranchPath → ℕ → Bool)
    (chart : ∀ a : Subtype (generated root (rebuilt A)), ∀ n,
      CheckedGraphAt a.val n → (A a.val n).isSome = true)
    (degree : BranchPath → ℕ)
    (zero : ∀ x, atlasLive root A x → degree x = 0 → ∃ d, leaf x d = true)
    (positive : ∀ x, atlasLive root A x → 0 < degree x →
      ∃ n, CheckedGraphAt (pathFamily root A x) n) :
    ∀ x, atlasLive root A x → (∃ d, leaf x d = true) ∨
      let a := pathTag root A x
      ∃ (n : ℕ) (C : SeedAtlas a.val n), A a.val n = Option.some C ∧
        ∃ L, (subfieldAtlas solvers ι empty L).dominates a.val n := by
  intro x hx
  rcases Nat.eq_zero_or_pos (degree x) with h | h
  · exact Or.inl (zero x hx h)
  obtain ⟨n,hg⟩ := positive x hx h
  have hc := chart (pathTag root A x) n hg
  cases e : A (pathTag root A x).val n with
  | none => simp [e] at hc
  | some C => exact Or.inr ⟨n,C,e,checkedGraphAt_dominates solvers ι empty prime hg⟩

#print axioms checkedGraphAt_dominates
#print axioms searchBranchClose
end Q473Plus.Effect.FiniteProof
