import Q473HilbertJointRankCount
import Q473HilbertJointFromGlued
open AlgebraicGeometry.Scheme.IdealSheafData Topology
set_option backward.isDefEq.respectTransparency false
namespace Q473Plus.Effect.Payload
open TopologicalSpace CategoryTheory CategoryTheory.Limits AlgebraicGeometry Atlas Atlas.Query
open UniformBombieriLang.BirationalTypes

open Q473Plus.Effect.FiniteProof GeometricFamily GeometricFamily.Ranked Degree
set_option maxHeartbeats 7500000

open GeometricFamily.Ranked.ChildTags
theorem hilbert_joint_rank_samples473 {K : Type} [Field K] [NumberField K] [Algebra K ℂ] [Encodable K] [DecidableEq K]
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
    (degree : ℕ)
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
    ∃ F : H.Family (G.π ≫ G.t), (∀ i, H.familyAlong473 F (U.f i) = families i) ∧
    ∃ g : G.X ⟶ Y, (∀ i, U.f i ≫ g = H.maps U (G.π ≫ G.t) families i) ∧ g ≫ q = (G.π ≫ G.t) ∧ IsIso g ∧
      (∃ (lift : AllFibrePoints189 G → hilbertChartPoints U (G.π ≫ G.t) K)
         (code : AllFibrePoints189 G → {z : Fin n → K // Query.holds (id : K → K) valid z}),
         (∀ x, (chartImage U (G.π ≫ G.t) (lift x)).val = x.2.val) ∧
         (∀ x, Joint.relation D.2.2.2 (id : K → K) (code x).val (w.param.localCode (lift x))) ∧
         (∀ x, (H.classify _ (w.decode (code x))).val = x.2.val ≫ g) ∧
         (∀ x, w.decode (code x) = H.fibre F (chartImage U (G.π ≫ G.t) (lift x))) ∧
         Function.Injective code) ∧
      ∀ (L : Type) [Field L] [Algebra K L] [FiniteDimensional K L],
        Module.finrank K L ≤ degree →
        ∀ (W : Type) (_ : W ↪ H.Family (Spec.map (CommRingCat.ofHom (algebraMap K L)))),
          Finite W ∧ Nat.card W ≤ ∑ i, degreeMaximum degree (b i) := by
  obtain ⟨b, trees, F, glued, g, localMaps, base, iso, _, count⟩ :=
    hilbert_joint_rank_count473 (E := E) U (G.π ≫ G.t) q refs H u families branchDim branch targetDim
      upper α field rep valid orbit D ok ambient embedded degree solvers ext geometry gt ref complexRef empty charts
  letI : IsIso g := iso
  obtain ⟨lift, code, image, relation, recover, decoded, inj, _⟩ :=
    HilbertGlobalData.jointFromGlued473 G U H u families ambient valid orbit D w F glued g localMaps
  refine ⟨b, trees, F, glued, g, localMaps, base, iso,
    ⟨lift, code, image, relation, recover, decoded, ?_⟩, count⟩
  intro x y h
  exact inj (congrArg (fun z => H.classify _ (w.decode z)) h)

#print axioms hilbert_joint_rank_samples473
end Q473Plus.Effect.Payload
