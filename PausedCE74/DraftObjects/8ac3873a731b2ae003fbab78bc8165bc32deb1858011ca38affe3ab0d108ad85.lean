import Q473HilbertJointPurity
namespace Q473Plus.Effect.Payload
open TopologicalSpace CategoryTheory CategoryTheory.Limits AlgebraicGeometry Atlas Atlas.Query
open UniformBombieriLang.BirationalTypes

open Q473Plus.Effect.FiniteProof GeometricFamily GeometricFamily.Ranked Degree
set_option maxHeartbeats 7500000

open GeometricFamily.Ranked.ChildTags
theorem hilbert_joint_reduced_model473 {K : Type} [Field K] [NumberField K] [Algebra K ℂ] [Encodable K] [DecidableEq K]
    {X Y : Scheme.{0}} [IsReduced X] [IsIntegral Y] 
    (U : X.OpenCover.{0}) (p : X ⟶ Spec (.of K)) (q : Y ⟶ Spec (.of K))
    [IsSeparated q] [IsSeparated p] [QuasiCompact p] [LocallyOfFiniteType p]
    
    {Z : Scheme.{0}} (H : FineHilbertRepresentation q) (u : Z ⟶ Y)
    (families : ∀ i, H.Family (U.f i ≫ p))
    (α : K) (field : Coeff) (rep : Payload.Represents field α)
    {n : ℕ} (valid : Query K (Fin n)) (orbit : Query K (Fin n ⊕ Fin n))
    (D : PresentationCode K n) (ok : Query.checkOrbit (fieldDecision decideAtlas α field rep) 1 valid orbit D = true)
    (ambient : ℕ) (embedded : ∀ (L : Type) [Field L] [IsAlgClosed L] [Algebra K L],
      Nonempty (HilbertEmbeddedCones (L := L) H u U p families ambient valid orbit D))
    [Algebra K Y.functionField] (d : ℕ)
    (hn : Algebra.trdeg K Y.functionField = d)
    (dn : topologicalKrullDim (closure ({genericPoint Y} : Set Y)) = d)
    (B : irreducibleComponents X → Scheme.{0}) [∀ W, IsReduced (B W)]
    (i : ∀ W, B W ⟶ X) [∀ W, IsClosedImmersion (i W)]
    (image : ∀ W, Set.range (i W) = W.val)
    (dimFormula : ∀ (W : irreducibleComponents X) [IsIntegral (B W)] (g : X ⟶ Y),
      g ≫ q = p → ∀ h : (i W ≫ g) (genericPoint (B W)) = genericPoint Y,
      ∃ m : ℕ, topologicalKrullDim W.val = m ∧
        letI := ((branchGenericMap (i W ≫ g) h).comp
          (algebraMap K Y.functionField)).toAlgebra
        Algebra.trdeg K (B W).functionField = m)
    (chart : ∀ x : X, ∃ U : Set X, IsOpen U ∧ IsIrreducible U ∧ x ∈ U)
    (branchLower : ∀ (g : X ⟶ Y), (∀ i, U.f i ≫ g = H.maps U p families i) → g ≫ q = p →
      ∀ W : irreducibleComponents X, g (genericPoints.ofComponent W).val = genericPoint Y →
      ∀ C : irreducibleComponents X,
      (¬ ∃ V : Set Y, IsOpen V ∧ V.Nonempty ∧ V ⊆ g '' C.val) →
      topologicalKrullDim W.val ≤ topologicalKrullDim C.val)
    (drop : ∀ (g : X ⟶ Y), (∀ i, U.f i ≫ g = H.maps U p families i) → g ≫ q = p →
      ∀ C : irreducibleComponents X,
      (¬ ∃ V : Set Y, IsOpen V ∧ V.Nonempty ∧ V ⊆ g '' C.val) →
      topologicalKrullDim C.val < topologicalKrullDim (closure ({genericPoint Y} : Set Y))) :
    IsIntegral X := by
  refine hilbert_joint_pure473 U p q H u families α field rep valid orbit D ok ambient
    embedded d hn dn ?_ chart branchLower drop
  intro g hg hp W hit
  have irr : IsIrreducible (Set.range (i W)) := by
    rw [image W]
    exact W.property.1
  letI : IrreducibleSpace (B W) := by
    let e := (i W).isClosedEmbedding.toIsEmbedding.toHomeomorph
    letI : IrreducibleSpace (Set.range (i W)) :=
      isIrreducible_iff_irreducibleSpace.mp irr
    exact e.symm.irreducibleSpace
  letI : IsIntegral (B W) := by infer_instance
  have mem : (genericPoints.ofComponent W).val ∈ Set.range (i W) := by
    rw [image W]
    exact (genericPoints.isGenericPoint_ofComponent W).mem
  obtain ⟨x,hx⟩ := mem
  have hi : i W (genericPoint (B W)) = (genericPoints.ofComponent W).val := by
    have hs := (genericPoint_specializes x).map (i W).continuous
    rw [hx] at hs
    apply hs.antisymm
    apply (genericPoints.isGenericPoint_ofComponent W).specializes
    rw [← image W]
    exact Set.mem_range_self _
  have h : (i W ≫ g) (genericPoint (B W)) = genericPoint Y := (congrArg g hi).trans hit
  obtain ⟨m,dm,hm⟩ := dimFormula W g hp h
  exact ⟨B W, inferInstance, i W, hi, m, dm, fun _ => hm⟩

end Q473Plus.Effect.Payload
