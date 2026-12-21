import Q473HilbertJointGluedCount
import Q473HilbertFamilyOrdered
import Q473HilbertFamilyTransport
open AlgebraicGeometry.Scheme.IdealSheafData Topology
set_option backward.isDefEq.respectTransparency false
namespace Q473Plus.Effect.Payload
open TopologicalSpace CategoryTheory CategoryTheory.Limits AlgebraicGeometry Atlas Atlas.Query
open UniformBombieriLang.BirationalTypes

open Q473Plus.Effect.FiniteProof GeometricFamily GeometricFamily.Ranked Degree
set_option maxHeartbeats 7500000

open GeometricFamily.Ranked.ChildTags
theorem hilbert_joint_ordered_count473 {K : Type} [Field K] [NumberField K] [Algebra K ℂ] [Encodable K] [DecidableEq K]
    {X Y : Scheme.{0}} [IsReduced X] [IsIntegral Y]
    (U : X.OpenCover.{0}) (p : X ⟶ Spec (.of K)) (q : Y ⟶ Spec (.of K))
    [IsSeparated p] [QuasiCompact p] [LocallyOfFiniteType p]
    [IsSeparated q] [Smooth q] (refs : SchemeCitations)
    {Z : Scheme.{0}} (H : FineHilbertRepresentation q) (u : Z ⟶ Y)
    (families : ∀ i, H.Family (U.f i ≫ p))
    (branchDim : ℕ)
    (branch : ∀ S : Closeds X, (S : Set X) ∈ irreducibleComponents X →
      topologicalKrullDim (vanishingIdeal S).subscheme = branchDim)
    [∀ Z : irreducibleComponents X, QuasiSober Z.val]
    [∀ y : Y, QuasiSober (closure ({y} : Set Y))]
    {E : Type} [Field E] [Algebra K E]
    (targetDim : ∃ n : ℕ, topologicalKrullDim Y = n ∧
      ∃ z : Fin n → Y.functionField,
        letI := hilbertStructureAlgebra473 q
        ∃ e : Y.functionField →ₐ[K] E,
          AlgebraicIndependent K (e ∘ z))
    (upper : ∀ (S : Closeds X), (S : Set X) ∈ irreducibleComponents X →
      ∀ [IsIntegral (vanishingIdeal S).subscheme],
        letI := hilbertStructureAlgebra473 ((vanishingIdeal S).subschemeι ≫ p)
        Algebra.trdeg K (vanishingIdeal S).subscheme.functionField ≤ branchDim)
    (α : K) (field : Coeff) (rep : Payload.Represents field α)
    {n : ℕ} (valid : Query K (Fin n)) (orbit : Query K (Fin n ⊕ Fin n))
    (D : PresentationCode K n) (ok : Query.checkOrbit (fieldDecision decideAtlas α field rep) 1 valid orbit D = true)
    (ambient : ℕ) (embedded : ∀ (L : Type) [Field L] [IsAlgClosed L] [Algebra K L],
      Nonempty (HilbertEmbeddedCones (L := L) H u U p families ambient valid orbit D))
    [Fintype U.I₀] [∀ i, IsAffine (U.X i)]
    (degree : ℕ)
    (solvers : primeSolverReference) (ext : NormalizedExtension)
    (geometry : ∀ {X : Scheme.{0}} [IsIntegral X] (t : X ⟶ Spec (CommRingCat.of ℂ))
      [Smooth t] [IsProper t] {I : Type} [Fintype I] (g : X ⟶ projective I)
      [IsClosedImmersion (prod.lift t g)], schnellOnModel t)
    (gt : ∀ i, ∀ {M : Type} [Field M] [Algebra ℂ M]
      (ι : K →+* ℂ) (y : algebraPoints (MvPolynomial.map ι '' hilbertEquations (hilbertChartEquations U p i)) M),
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
      (∀ i e, 1 ≤ e → e ≤ degree → Tree (cutRanked (hilbertEquations (hilbertChartEquations U p i)) e) (b i e)) ∧
    ∃ F : H.Family p, (∀ i, H.familyAlong473 F (U.f i) = families i) ∧
    ∃ g : X ⟶ Y, (∀ i, U.f i ≫ g = H.maps U p families i) ∧ g ≫ q = p ∧ IsIso g ∧
      (∀ (L : Type) [Field L] [Algebra K L] (l : ℕ) (z : Fin l → markedPoints p L),
        List.ofFn (fun i => (H.classify _ (H.fibre F (z i))).val) =
          List.ofFn (fun i => (z i).val ≫ g) ∧
        (List.ofFn (fun i => H.fibre F (z i))).length = l ∧
        ∀ i j, H.fibre F (z i) = H.fibre F (z j) ↔ z i = z j) ∧
      ∀ (L : Type) [Field L] [Algebra K L] [FiniteDimensional K L],
        Module.finrank K L ≤ degree →
        ∀ (W : Type) (_ : W ↪ H.Family (Spec.map (CommRingCat.ofHom (algebraMap K L)))),
          Finite W ∧ Nat.card W ≤ ∑ i, degreeMaximum degree (b i) := by
  obtain ⟨d, hd, z, e, independent⟩ := targetDim
  have target : ∃ m : ℕ, topologicalKrullDim Y = m ∧
      ∃ w : Fin m → Y.functionField,
        letI := hilbertStructureAlgebra473 q
        AlgebraicIndependent K w := by
    letI := hilbertStructureAlgebra473 q
    exact ⟨d, hd, z, AlgebraicIndependent.of_comp e independent⟩
  obtain ⟨b, trees, ⟨F, glued, _⟩, g, localMaps, base, iso, count⟩ :=
    hilbert_joint_glued_count473 U p q refs H u families branchDim (by
      intro W
      let S : Closeds X := ⟨W.val, isClosed_of_mem_irreducibleComponents W.val W.property⟩
      refine ⟨(vanishingIdeal S).subscheme, (vanishingIdeal S).subschemeι,
        inferInstance, ?_, branch S W.property⟩
      change Set.range (vanishingIdeal S).subschemeι = (S : Set X)
      rw [range_subschemeι, coe_support_vanishingIdeal]) target upper
      α field rep valid orbit D ok ambient embedded degree solvers ext geometry gt ref complexRef empty charts
  letI : IsIso g := iso
  refine ⟨b, trees, F, glued, g, localMaps, base, iso, ?_, count⟩
  intro L _ _ l sample
  exact H.familyOrdered473 F g (H.familyFromCharts473 U p families F glued g localMaps) sample

#print axioms hilbert_joint_ordered_count473
end Q473Plus.Effect.Payload
