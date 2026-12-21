import Q473HilbertGenericDimension
import Q473HilbertJointDirectOpen
import Q473HilbertPolarPureImage
import Q473HilbertCanonicalBranch
import HilbertPolarGeometry
import HilbertGeometryCode
import Q473HilbertJointPurity
namespace Q473Plus.Effect.Payload
open TopologicalSpace CategoryTheory CategoryTheory.Limits AlgebraicGeometry Atlas Atlas.Query
open UniformBombieriLang.BirationalTypes

open Q473Plus.Effect.FiniteProof GeometricFamily GeometricFamily.Ranked Degree
set_option maxHeartbeats 7500000

open GeometricFamily.Ranked.ChildTags
open Scheme.IdealSheafData Topology
set_option backward.isDefEq.respectTransparency false
theorem hilbert_polar_generic_open473 {K : Type} [Field K] [NumberField K] [Algebra K ℂ] [Encodable K] [DecidableEq K]
    {X Y : Scheme.{0}} [IsReduced X] [IsIntegral Y] 
    (U : X.OpenCover.{0}) (p : X ⟶ Spec (.of K)) (q : Y ⟶ Spec (.of K))
    [Smooth q] (refs : SchemeCitations) [IsSeparated q] [IsSeparated p] [QuasiCompact p] [LocallyOfFiniteType p]
    
    {Z : Scheme.{0}} (H : FineHilbertRepresentation q) (u : Z ⟶ Y)
    (families : ∀ i, H.Family (U.f i ≫ p))
    (α : K) (field : Coeff) (rep : Payload.Represents field α)
    {n : ℕ} (valid : Query K (Fin n)) (orbit : Query K (Fin n ⊕ Fin n))
    (D : PresentationCode K n) (ok : Query.checkOrbit (fieldDecision decideAtlas α field rep) 1 valid orbit D = true)
    (ambient : ℕ) (geometry : ∀ (L : Type) [Field L] [IsAlgClosed L] [Algebra K L],
      Nonempty (HilbertPolarGeometry (L := L) H u U p families ambient valid orbit D))
    [Algebra K Y.functionField] (d : ℕ)
    (hn : Algebra.trdeg K Y.functionField = d)
    (dn : topologicalKrullDim (closure ({genericPoint Y} : Set Y)) = d)
    (dimFormula : ∀ (S : Closeds X) [IsIntegral (vanishingIdeal S).subscheme]
      (g : X ⟶ Y), g ≫ q = p →
      ∀ h : ((vanishingIdeal S).subschemeι ≫ g)
          (genericPoint (vanishingIdeal S).subscheme) = genericPoint Y,
      ∃ m : ℕ, topologicalKrullDim (vanishingIdeal S).subscheme = m ∧
        letI := ((branchGenericMap ((vanishingIdeal S).subschemeι ≫ g) h).comp
          (algebraMap K Y.functionField)).toAlgebra
        Algebra.trdeg K (vanishingIdeal S).subscheme.functionField = m)
    (pure : ∀ W C : irreducibleComponents X,
      topologicalKrullDim W.val = topologicalKrullDim C.val)
    (imageBound : ∀ (g : X ⟶ Y), (∀ i, U.f i ≫ g = H.maps U p families i) → g ≫ q = p →
      ∀ C : irreducibleComponents X,
        topologicalKrullDim C.val ≤ topologicalKrullDim (closure (g '' C.val)))
    (strict : ∀ y : Y, y ≠ genericPoint Y →
      topologicalKrullDim (closure ({y} : Set Y)) <
        topologicalKrullDim (closure ({genericPoint Y} : Set Y))) :
    IsIntegral X ∧ ∃! g : X ⟶ Y, (∀ i, U.f i ≫ g = H.maps U p families i) ∧
      g ≫ q = p ∧ Function.Bijective g ∧
      (∀ (F : Type) [Field F] [IsAlgClosed F],
        Function.Bijective (fun x : Spec (.of F) ⟶ X => x ≫ g)) ∧
      LocallyQuasiFinite g ∧ IsOpenImmersion g ∧ IsIso g := by
  have embedded : ∀ (L : Type) [Field L] [IsAlgClosed L] [Algebra K L],
      Nonempty (HilbertEmbeddedCones (L := L) H u U p families ambient valid orbit D) := by
    intro L inst closed alg
    obtain ⟨w⟩ := geometry L
    obtain ⟨marked⟩ := HilbertPolarGeometry.marked H u U p families ambient valid orbit D w
    exact HilbertMarkedGeometry.embedded H u U p families ambient valid orbit D marked
  obtain ⟨g, ⟨hg, hp, bij, geom⟩, uniq⟩ := hilbert_joint_direct473 U p q H u families
    α field rep valid orbit D ok ambient embedded
  have integral : IsIntegral X := by
    refine hilbert_integral_generic_dimension473 g bij K d hn dn ?_ pure (imageBound g hg hp) strict
    intro W hit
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
    have mem : (genericPoints.ofComponent W).val ∈ Set.range j := by
      rw [image]
      exact (genericPoints.isGenericPoint_ofComponent W).mem
    obtain ⟨x,hx⟩ := mem
    have hi : j (genericPoint (vanishingIdeal S).subscheme) = (genericPoints.ofComponent W).val := by
      have hs := (genericPoint_specializes x).map j.continuous
      rw [hx] at hs
      refine (hs.antisymm ?_).eq
      apply (genericPoints.isGenericPoint_ofComponent W).specializes
      rw [← image]
      exact Set.mem_range_self _
    have h : (j ≫ g) (genericPoint (vanishingIdeal S).subscheme) = genericPoint Y :=
      (congrArg g hi).trans hit
    obtain ⟨m,dm,hm⟩ := dimFormula S g hp h
    have eq := IsHomeomorph.topologicalKrullDim_eq _ j.isEmbedding.toHomeomorph.isHomeomorph
    rw [image] at eq
    exact ⟨_, inferInstanceAs (IsIntegral (vanishingIdeal S).subscheme), j, hi, m,
      eq.symm.trans dm, fun _ => hm⟩


  refine ⟨integral, ?_⟩
  letI : IsIntegral X := integral
  obtain ⟨f, hf, hfp, _, lq, opn, iso⟩ := hilbert_joint_direct_open473 U p q refs H u families
    α field rep valid orbit D ok ambient embedded
  obtain ⟨a, _, glue⟩ := hilbert_joint_overlap_glued473 U p q H u families
    α field rep valid orbit D ok ambient embedded
  have same : f = g := (glue f ⟨hf, hfp⟩).trans (glue g ⟨hg, hp⟩).symm
  subst f
  exact ⟨g, ⟨hg, hp, bij, geom, lq, opn, iso⟩,
    fun h hh => uniq h ⟨hh.1, hh.2.1, hh.2.2.1, hh.2.2.2.1⟩⟩

end Q473Plus.Effect.Payload

