import AtlasSourceAffinePair
import Q473Plus.Effect.ProjectiveProper
namespace Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
set_option maxHeartbeats 4000000
set_option synthInstance.maxSize 5000

theorem sourceClosure {U B P : Scheme.{0}} [IsIntegral U] (p : U ⟶ B) (g : U ⟶ P)
    [IsImmersion (prod.lift p g)] [QuasiCompact (prod.lift p g)] :
    ∃ (M : Scheme.{0}) (q : M ⟶ B) (G : M ⟶ P) (j : U ⟶ M),
      IsIntegral M ∧ IsOpenImmersion j ∧ IsDominant j ∧ j ≫ q = p ∧
      j ≫ G = g ∧ IsClosedImmersion (prod.lift q G) := by
  let f := prod.lift p g
  have fac : f.toImage ≫ f.imageι = f := f.toImage_imageι
  have eq : prod.lift (f.imageι ≫ prod.fst) (f.imageι ≫ prod.snd) = f.imageι := by
    apply prod.hom_ext <;> simp
  have irr : IrreducibleSpace f.image := by
    apply (irreducibleSpace_def _).mpr
    have ir := (IrreducibleSpace.isIrreducible_univ _).image f.toImage f.toImage.continuous.continuousOn
    rw [Set.image_univ] at ir
    change IsIrreducible (Set.univ : Set ↥f.image)
    rw [← f.toImage.denseRange.closure_eq]
    exact ir.closure
  have red : IsReduced f.image := by
    refine ⟨fun W => ⟨fun s hs => ?_⟩⟩
    apply TopCat.Presheaf.section_ext f.image.sheaf W s 0
    intro x hx
    obtain ⟨S,hS,e⟩ := f.imageι.isEmbedding.isInducing.isOpen_iff.mp W.isOpen
    let V : (B ⨯ P).Opens := ⟨S,hS⟩
    have eqW : f.imageι ⁻¹ᵁ V = W := by ext y; exact Set.ext_iff.mp e y
    obtain ⟨T,hT,xt,le⟩ := exists_isAffineOpen_mem_and_subset
      (show f.imageι x ∈ V from (show x ∈ f.imageι ⁻¹ᵁ V by rwa [eqW]))
    have hle : f.imageι ⁻¹ᵁ T ≤ W := by rw [← eqW]; exact fun _ h => le h
    have redT : _root_.IsReduced Γ(f.image, f.imageι ⁻¹ᵁ T) :=
      isReduced_of_injective _ (f.toImage_app_injective ⟨T,hT⟩)
    have zero := (hs.map (f.image.presheaf.map (homOfLE hle).op).hom).eq_zero
    rw [map_zero]
    refine (f.image.presheaf.germ_res_apply (homOfLE hle) x xt s).symm.trans ?_
    exact (congrArg (fun a => f.image.presheaf.germ _ x xt a) zero).trans (map_zero _)
  refine ⟨f.image, f.imageι ≫ prod.fst, f.imageι ≫ prod.snd, f.toImage,
    (isIntegral_iff_irreducibleSpace_and_isReduced _).mpr ⟨irr,red⟩,
    inferInstance, inferInstance, ?_, ?_, ?_⟩
  · rw [← Category.assoc, fac]
    exact prod.lift_fst p g
  · rw [← Category.assoc, fac]
    exact prod.lift_snd p g
  · rw [eq]
    infer_instance
#print axioms sourceClosure
end Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags
