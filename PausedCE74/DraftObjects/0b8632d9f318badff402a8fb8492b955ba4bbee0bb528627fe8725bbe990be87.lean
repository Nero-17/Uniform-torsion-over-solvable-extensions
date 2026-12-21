import Q473HilbertBranchStructureIntegral
import Q473HilbertJointDirect
import Q473HilbertJointDirectOpen
import Q473HilbertStrictClosure
import HilbertMapProperties
import HilbertSmoothClassified
import ClassDominant
import ClassPurity
import CommonChartCount
import HilbertChartScoped
namespace Q473Plus.Effect.Payload
open TopologicalSpace CategoryTheory CategoryTheory.Limits AlgebraicGeometry Atlas Atlas.Query
open UniformBombieriLang.BirationalTypes

open Q473Plus.Effect.FiniteProof GeometricFamily GeometricFamily.Ranked Degree
set_option maxHeartbeats 7500000

open GeometricFamily.Ranked.ChildTags
theorem hilbert_joint_direct_count473 {K : Type} [Field K] [NumberField K] [Algebra K ℂ] [Encodable K] [DecidableEq K]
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
    (targetDim : letI := hilbertStructureAlgebra473 q
                 ∃ n : ℕ, Algebra.trdeg K Y.functionField = n ∧
                   topologicalKrullDim (closure ({genericPoint Y} : Set Y)) = n)
    (models : ∀ W : irreducibleComponents X, ∃ (B : Scheme.{0}) (_ : IsIntegral B)
        (i : B ⟶ X), i (genericPoint B) = (genericPoints.ofComponent W).val ∧
        (letI := hilbertStructureAlgebra473 (i ≫ p)
         Algebra.trdeg K B.functionField = branchDim))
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
  have dropDim : ∀ y : Y, y ≠ genericPoint Y →
      topologicalKrullDim (closure ({y} : Set Y)) <
        topologicalKrullDim (closure ({genericPoint Y} : Set Y)) := by
    obtain ⟨d, _, dim⟩ := targetDim
    exact hilbertStrictClosure473 dim
  haveI : IsIntegral X := by
    refine hilbert_branch_structure_integral473 g₀ bij
      (fun Z W => (dimAt Z).trans (dimAt W).symm) generic q p base targetDim ?_ dropDim
    intro W w hw _
    obtain ⟨B, hB, i, hi, tr⟩ := models W
    have ew : (genericPoints.ofComponent W).val = w := by
      have hg := genericPoints.isGenericPoint_ofComponent W
      have mem₁ : (genericPoints.ofComponent W).val ∈ W.val := by
        change closure ({(genericPoints.ofComponent W).val} : Set X) = W.val at hg
        rw [← hg]
        exact subset_closure (Set.mem_singleton _)
      have mem₂ : w ∈ W.val := by
        change closure ({w} : Set X) = W.val at hw
        rw [← hw]
        exact subset_closure (Set.mem_singleton _)
      exact ((hg.specializes mem₂).antisymm (hw.specializes mem₁)).eq
    exact ⟨B, hB, i, hi.trans ew, branchDim, tr, dimAt W⟩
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

#print axioms hilbert_joint_direct_count473
end Q473Plus.Effect.Payload

