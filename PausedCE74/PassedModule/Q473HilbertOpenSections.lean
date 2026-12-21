import Q473HilbertSourceSections

namespace Q473Plus.Effect.Payload
open AlgebraicGeometry CategoryTheory

theorem hilbert_open_sections473 {X : Scheme.{0}} (U : X.OpenCover.{0})
    (affine : ∀ i, IsAffine (U.X i))
    (ambient : ∀ i, ∃ B : Scheme.{0}, IsIntegral B ∧
      ∃ j : U.X i ⟶ B, IsOpenImmersion j) :
    ∀ x : X, IsDomain Γ(U.X (U.idx x), ⊤) ∧
      IsOpen (Set.range (U.f (U.idx x))) ∧
      IsIrreducible (Set.range (U.f (U.idx x))) ∧ x ∈ Set.range (U.f (U.idx x)) := by
  intro x
  obtain ⟨y, hy⟩ := U.covers x
  obtain ⟨B, hB, j, hj⟩ := ambient (U.idx x)
  letI := affine (U.idx x)
  letI : Nonempty (U.X (U.idx x)) := ⟨y⟩
  letI : IsIntegral B := hB
  letI : IsOpenImmersion j := hj
  letI : IsIntegral (U.X (U.idx x)) := isIntegral_of_isOpenImmersion j
  letI : Nonempty (Spec Γ(U.X (U.idx x), ⊤)) :=
    ⟨(U.X (U.idx x)).isoSpec.hom y⟩
  refine ⟨(affine_isIntegral_iff Γ(U.X (U.idx x), ⊤)).mp
    (isIntegral_of_isOpenImmersion (U.X (U.idx x)).isoSpec.inv),
    (U.f (U.idx x)).isOpenEmbedding.isOpen_range, ?_, y, hy⟩
  simpa only [Set.image_univ] using
    (IrreducibleSpace.isIrreducible_univ (U.X (U.idx x))).image
      (U.f (U.idx x)) (U.f (U.idx x)).continuous.continuousOn

#print axioms hilbert_open_sections473
end Q473Plus.Effect.Payload
