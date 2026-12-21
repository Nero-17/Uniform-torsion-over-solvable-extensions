import Q473HilbertBranchStructureIntegral
import Q473HilbertStructureBounds
import Q473Plus.Effect.ClosedSupport
import Q473HilbertJointDirect
import Q473HilbertJointDirectOpen
import Q473HilbertStrictClosure
import HilbertMapProperties
import HilbertSmoothClassified
import ClassDominant
import ClassPurity
import CommonChartCount
import HilbertChartScoped
open AlgebraicGeometry.Scheme.IdealSheafData Topology
set_option backward.isDefEq.respectTransparency false
namespace Q473Plus.Effect.Payload
open TopologicalSpace CategoryTheory CategoryTheory.Limits AlgebraicGeometry Atlas Atlas.Query
open UniformBombieriLang.BirationalTypes

open Q473Plus.Effect.FiniteProof GeometricFamily GeometricFamily.Ranked Degree
set_option maxHeartbeats 7500000

open GeometricFamily.Ranked.ChildTags
theorem hilbert_joint_coordinate_count473 {K : Type} [Field K] [NumberField K] [Algebra K ℂ] [Encodable K] [DecidableEq K]
    {X Y : Scheme.{0}} [IsReduced X] [IsIntegral Y]
    (U : X.OpenCover.{0}) (p : X ⟶ Spec (.of K)) (q : Y ⟶ Spec (.of K))
    [IsSeparated p] [QuasiCompact p] [LocallyOfFiniteType p]
    [IsSeparated q] [Smooth q] (refs : SchemeCitations)
    {Z : Scheme.{0}} (H : FineHilbertRepresentation q) (u : Z ⟶ Y)
    (families : ∀ i, H.Family (U.f i ≫ p))
    (branchDim : ℕ)
    (dimAt : ∀ Z : irreducibleComponents X, topologicalKrullDim Z.val = branchDim)

    [∀ Z : irreducibleComponents X, QuasiSober Z.val]
    [∀ y : Y, QuasiSober (closure ({y} : Set Y))]
    (targetDim : ∃ n : ℕ, topologicalKrullDim Y = n ∧
      ∃ z : Fin n → Y.functionField,
        letI := hilbertStructureAlgebra473 q
        AlgebraicIndependent K z)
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
    ∃ g : X ⟶ Y, (∀ i, U.f i ≫ g = H.maps U p families i) ∧ g ≫ q = p ∧ IsIso g ∧
      ∀ (L : Type) [Field L] [Algebra K L] [FiniteDimensional K L],
        Module.finrank K L ≤ degree →
        ∀ (W : Type) (_ : W ↪ H.Family (Spec.map (CommRingCat.ofHom (algebraMap K L)))),
          Finite W ∧ Nat.card W ≤ ∑ i, degreeMaximum degree (b i) := by
  obtain ⟨g₀, ⟨localMaps, base, bij, geom⟩, _⟩ := hilbert_joint_direct473 U p q H u families
    α field rep valid orbit D ok ambient embedded
  letI : LocallyOfFiniteType g₀ := (hilbert_map_properties p q g₀ base).2.2
  have generic : ∀ W : irreducibleComponents X, ∃ w : X, IsGenericPoint w W.val :=
    fun W => ⟨(genericPoints.ofComponent W).val, genericPoints.isGenericPoint_ofComponent W⟩
  obtain ⟨d, hd, z, independent⟩ := targetDim
  have target : topologicalKrullDim (closure ({genericPoint Y} : Set Y)) = d := by
    rw [show closure ({genericPoint Y} : Set Y) = Set.univ from genericPoint_spec Y]
    exact (IsHomeomorph.topologicalKrullDim_eq _ (Homeomorph.Set.univ Y).isHomeomorph).trans hd
  have low : letI := hilbertStructureAlgebra473 q
             (d : Cardinal) ≤ Algebra.trdeg K Y.functionField := by
    letI := hilbertStructureAlgebra473 q
    change AlgebraicIndependent K z at independent
    simpa using independent.cardinalMk_le_trdeg
  have dims := hilbert_branch_structure_bounds473 g₀ bij
    (fun Z W => (dimAt Z).trans (dimAt W).symm) generic q p base
    ⟨d, low, target⟩ (by
      intro W w hw _
      let S : Closeds X := ⟨W.val, isClosed_of_mem_irreducibleComponents W.val W.property⟩
      let j := (vanishingIdeal S).subschemeι
      have image : Set.range j = W.val := by
        unfold j
        rw [range_subschemeι, coe_support_vanishingIdeal] <;> rfl
      have irr : IsIrreducible (Set.range j) := by
        rw [image]
        exact W.property.1
      haveI : IrreducibleSpace (vanishingIdeal S).subscheme :=
        j.isEmbedding.toHomeomorph.irreducibleSpace_iff.mpr
          (isIrreducible_iff_irreducibleSpace.mp irr)
      haveI := vanishingSubscheme_reduced S
      haveI : IsIntegral (vanishingIdeal S).subscheme :=
        isIntegral_of_irreducibleSpace_of_isReduced _
      have mem : w ∈ Set.range j := by rw [image]; exact hw.mem
      obtain ⟨x,hx⟩ := mem
      have hi : j (genericPoint (vanishingIdeal S).subscheme) = w := by
        have hs := (genericPoint_specializes x).map j.continuous
        rw [hx] at hs
        refine (hs.antisymm ?_).eq
        apply hw.specializes
        rw [← image]
        exact Set.mem_range_self _
      exact ⟨(vanishingIdeal S).subscheme, inferInstance, j, hi, branchDim,
        upper S W.property, dimAt W⟩) (hilbertStrictClosure473 target)
  haveI : IsIntegral X := by
    apply hilbert_integral_of_generic_images g₀ bij
    intro W
    obtain ⟨w, hw⟩ := generic W
    exact ⟨w, hw, (dims W w hw).1⟩
  obtain ⟨sep,qc,ft⟩ := hilbert_map_properties p q g₀ base
  letI : LocallyQuasiFinite g₀ := LocallyQuasiFinite.of_injective bij.1
  have iso : IsIso g₀ := by
    apply classifying_iso g₀ q refs
    intro L _ _ _
    constructor
    · intro x y h
      apply Subtype.ext
      exact (geom L).1 (congrArg Subtype.val h)
    · intro y
      obtain ⟨x,hx⟩ := (geom L).2 y.val
      refine ⟨⟨x,?_⟩,Subtype.ext hx⟩
      change x ≫ g₀ = y.val at hx
      rw [← Category.assoc, hx]
      exact y.property
  let E := hilbertChartEquations U p
  obtain ⟨eqv,chartBase⟩ := (hilbert_cover_presentation U p).choose_spec.choose_spec
  obtain ⟨b, trees, count⟩ := smoothChartCount (fun i => hilbertEquations (E i)) degree
    solvers refs ext geometry gt ref complexRef empty charts
  refine ⟨b,trees,g₀,localMaps,base,iso,?_⟩
  intro L _ _ _ hL W w
  obtain ⟨chart,surj⟩ := hilbert_affine_cover U p E eqv chartBase L
  obtain ⟨hf,hc⟩ := hilbert_points_bound g₀ base (count L hL chart surj)
  let j : W ↪ markedPoints q L :=
    w.trans (H.classify (Spec.map (CommRingCat.ofHom (algebraMap K L)))).toEmbedding
  letI := hf
  exact ⟨Finite.of_injective j j.injective, (Nat.card_le_card_of_injective j j.injective).trans hc⟩

#print axioms hilbert_joint_coordinate_count473
end Q473Plus.Effect.Payload

