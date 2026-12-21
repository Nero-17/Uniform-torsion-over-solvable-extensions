import Q473HilbertJointRankSamples
open AlgebraicGeometry.Scheme.IdealSheafData Topology
set_option backward.isDefEq.respectTransparency false
namespace Q473Plus.Effect.Payload
open TopologicalSpace CategoryTheory CategoryTheory.Limits AlgebraicGeometry Atlas Atlas.Query
open UniformBombieriLang.BirationalTypes

open Q473Plus.Effect.FiniteProof GeometricFamily GeometricFamily.Ranked Degree
set_option maxHeartbeats 7500000

open GeometricFamily.Ranked.ChildTags
theorem hilbert_joint_all_fibres473 {K : Type} [Field K] [NumberField K] [Algebra K ℂ] [Encodable K] [DecidableEq K]
    (G : GeometricFamily K) {Y : Scheme.{0}} [IsReduced G.X] [IsIntegral Y]
    (U : G.X.OpenCover.{0}) (q : Y ⟶ Spec (.of K))
    [IsSeparated (G.π ≫ G.t)] [QuasiCompact (G.π ≫ G.t)] [LocallyOfFiniteType (G.π ≫ G.t)]
    [IsSeparated q] [Smooth q] (refs : SchemeCitations)
    {Z : Scheme.{0}} (H : FineHilbertRepresentation q) (u : Z ⟶ Y)
    (families : ∀ i, H.Family (U.f i ≫ (G.π ≫ G.t)))
    (branchDim : ℕ)
    (branch : ∀ S : Closeds G.X, (S : Set G.X) ∈ irreducibleComponents G.X →
      ∃ (rank : IrreducibleCloseds (vanishingIdeal S).subscheme → Fin (branchDim + 1))
        (chain : Fin (branchDim + 1) → IrreducibleCloseds (vanishingIdeal S).subscheme),
        StrictMono rank ∧ StrictMono chain)
    [∀ Z : irreducibleComponents G.X, QuasiSober Z.val]
    [∀ y : Y, QuasiSober (closure ({y} : Set Y))]
    {E : Type} [Field E] [Algebra K E]
    (targetDim : ∃ n : ℕ, topologicalKrullDim Y = n ∧
      ∃ z : Fin n → Y.functionField,
        letI := hilbertStructureAlgebra473 q
        ∃ e : Y.functionField →ₐ[K] E,
          ∃ (A : Subalgebra K E) (hz : ∀ i, e (z i) ∈ A)
            (r : A →ₐ[K] MvPolynomial (Fin n) K),
            ∀ i, r ⟨e (z i), hz i⟩ = MvPolynomial.X i)
    (upper : ∀ (S : Closeds G.X), (S : Set G.X) ∈ irreducibleComponents G.X →
      ∀ [IsIntegral (vanishingIdeal S).subscheme],
        letI := hilbertStructureAlgebra473 ((vanishingIdeal S).subschemeι ≫ (G.π ≫ G.t))
        Algebra.trdeg K (vanishingIdeal S).subscheme.functionField ≤ branchDim)
    (α : K) (field : Coeff) (rep : Payload.Represents field α)
    {n : ℕ} (valid : Query K (Fin n)) (orbit : Query K (Fin n ⊕ Fin n))
    (D : PresentationCode K n) (ok : Query.checkOrbit (fieldDecision decideAtlas α field rep) 1 valid orbit D = true)
    (ambient : ℕ) (embedded : ∀ (L : Type) [Field L] [IsAlgClosed L] [Algebra K L],
      Nonempty (HilbertEmbeddedCones (L := L) H u U (G.π ≫ G.t) families ambient valid orbit D))
    (w : HilbertGlobalData (L := K) H u U (G.π ≫ G.t) families ambient valid orbit D)
    [Fintype U.I₀] [∀ i, IsAffine (U.X i)]
    (degree : ℕ) (positive : 1 ≤ degree)
    (solvers : primeSolverReference) (ext : NormalizedExtension)
    (geometry : ∀ {X : Scheme.{0}} [IsIntegral X] (t : X ⟶ Spec (CommRingCat.of ℂ))
      [Smooth t] [IsProper t] {I : Type} [Fintype I] (g : X ⟶ projective I)
      [IsClosedImmersion (prod.lift t g)], schnellOnModel t)
    (gt : ∀ i, ∀ {M : Type} [Field M] [Algebra ℂ M]
      (ι : K →+* ℂ) (y : algebraPoints (MvPolynomial.map ι '' hilbertEquations (hilbertChartEquations U (G.π ≫ G.t) i)) M),
      GeneralType ℂ (IntermediateField.adjoin ℂ (Set.range y.val)))
    (ref : SimmonsTowsner (AlgebraicClosure K))
    (complexRef : SimmonsTowsner ℂ)
    (empty : ∀ {L : Type} [Field L] [NumberField L] {Y : Scheme.{0}}
      (t : Y ⟶ Spec (CommRingCat.of L)), emptyLogReference t)
    (charts : ∀ (d : Ranked K) (m : ℕ),
      GeometricallyIntegral d.family.π → SmoothOfRelativeDimension m d.family.π →
      ComplexPromised d → IsIntegral d.family.B → LocallyOfFiniteType d.family.t →
      Smooth d.family.t → GeometricallyIntegral d.family.t → 0 < m → (∃ b, d.family.valid b) →
      ChildTags.DominantChartInput d) :
    ∃ b : U.I₀ → ℕ → ℕ,
      (∀ i e, 1 ≤ e → e ≤ degree → Tree (cutRanked (hilbertEquations (hilbertChartEquations U (G.π ≫ G.t) i)) e) (b i e)) ∧
      Finite (AllFibrePoints189 G) ∧
      Nat.card (AllFibrePoints189 G) ≤ ∑ i, degreeMaximum degree (b i) ∧
      ∀ t, G.valid t → Finite (G.points t) ∧
        Nat.card (G.points t) ≤ ∑ i, degreeMaximum degree (b i) := by
  obtain ⟨b, trees, F, glued, g, localMaps, base, iso,
    ⟨lift, code, image, relation, recover, decoded, inj⟩, count⟩ :=
    hilbert_joint_rank_samples473 (E := E) G U q refs H u families branchDim branch targetDim
      upper α field rep valid orbit D ok ambient embedded w degree solvers ext geometry gt ref complexRef empty charts
  letI : IsIso g := iso
  have inject : Function.Injective (fun x => w.decode (code x)) := by
    intro x y h
    have same := congrArg Subtype.val (congrArg (H.classify (Spec.map (CommRingCat.ofHom (algebraMap K K)))) h)
    change (H.classify _ (w.decode (code x))).val =
      (H.classify _ (w.decode (code y))).val at same
    rw [recover x, recover y] at same
    have he := (cancel_mono g).mp same
    rcases x with ⟨a,x⟩
    rcases y with ⟨b,y⟩
    change x.val = y.val at he
    have ab : a = b := Subtype.ext (x.property.1.symm.trans
      ((congrArg (fun z => z ≫ G.π) he).trans y.property.1))
    cases ab
    have xy : x = y := Subtype.ext he
    cases xy
    rfl
  have deg : Module.finrank K K ≤ degree := by simpa using positive
  obtain ⟨finite, bound⟩ := count K deg (AllFibrePoints189 G) ⟨_, inject⟩
  refine ⟨b, trees, finite, bound, ?_⟩
  intro t ht
  let j : G.points t → AllFibrePoints189 G := fun x => ⟨⟨t, ht⟩, x⟩
  have ji : Function.Injective j := by
    intro x y h
    exact Subtype.ext (congrArg (fun a : AllFibrePoints189 G => a.2.val) h)
  letI := finite
  exact ⟨Finite.of_injective j ji, (Nat.card_le_card_of_injective j ji).trans bound⟩

#print axioms hilbert_joint_all_fibres473
end Q473Plus.Effect.Payload
