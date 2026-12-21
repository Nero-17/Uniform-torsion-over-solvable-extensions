import Q473HilbertChartSections

namespace Q473Plus.Effect.Payload
open AlgebraicGeometry CategoryTheory

theorem hilbert_sections_image473 {X : Scheme.{0}} (U : X.OpenCover.{0})
    (affine : ∀ i, IsAffine (U.X i))
    (domains : ∀ x : X, IsDomain Γ(U.X (U.idx x), ⊤)) (x : X) :
    ∃ f : Spec Γ(U.X (U.idx x), ⊤) ⟶ X, IsOpenImmersion f ∧
      Set.range f = Set.range (U.f (U.idx x)) ∧
      IsOpen (Set.range f) ∧ IsIrreducible (Set.range f) ∧ x ∈ Set.range f := by
  letI := affine (U.idx x)
  letI : IsIntegral (Spec Γ(U.X (U.idx x), ⊤)) :=
    (affine_isIntegral_iff _).mpr (domains x)
  let f := (U.X (U.idx x)).isoSpec.inv ≫ U.f (U.idx x)
  have range_eq : Set.range f = Set.range (U.f (U.idx x)) := by
    ext z
    constructor
    · rintro ⟨y, rfl⟩
      exact ⟨(U.X (U.idx x)).isoSpec.inv y, rfl⟩
    · rintro ⟨y, rfl⟩
      refine ⟨(U.X (U.idx x)).isoSpec.hom y, ?_⟩
      change ((U.X (U.idx x)).isoSpec.hom ≫
        (U.X (U.idx x)).isoSpec.inv ≫ U.f (U.idx x)) y = _
      rw [Iso.hom_inv_id_assoc]
  refine ⟨f, inferInstance, range_eq, f.isOpenEmbedding.isOpen_range, ?_, ?_⟩
  · simpa only [Set.image_univ] using
      (IrreducibleSpace.isIrreducible_univ (Spec Γ(U.X (U.idx x), ⊤))).image
        f f.continuous.continuousOn
  · rw [range_eq]
    exact U.covers x

#print axioms hilbert_sections_image473
end Q473Plus.Effect.Payload
