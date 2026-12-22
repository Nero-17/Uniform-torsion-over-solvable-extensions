import Q473Plus.Effect.UniformDropField
namespace Q473Plus.Effect
open PrimeSpectrum
open scoped TensorProduct

theorem restricted_from_field {A B : Type} [CommRing A] [CommRing B] [Algebra A B]
    (a : A) (s : B) {n : WithBot ENat}
    (h : ∀ (E : Type) [Field E] [Algebra A E], algebraMap A E a ≠ 0 →
      topologicalKrullDim ↥((basicOpen ((1 : E) ⊗ₜ[A] s) : Set (PrimeSpectrum (E ⊗[A] B)))ᶜ) < n) :
    ∀ p ∈ basicOpen a,
      topologicalKrullDim ↥((@Subtype.val _ (fun x => x ∈ comap (algebraMap A B) ⁻¹' {p})) ⁻¹'
        (basicOpen s : Set (PrimeSpectrum B))ᶜ) < n := by
  intro p hp
  let E := p.asIdeal.ResidueField
  have he := h E (fun eq => hp (Ideal.algebraMap_residueField_eq_zero.mp eq))
  rw [Q473Plus.Dominance.quotFiber_dim, ringKrullDim_eq_of_ringEquiv
    (Algebra.TensorProduct.tensorQuotientEquiv (R := A) E B E (Ideal.span {s})).toRingEquiv,
    Ideal.map_span, Set.image_singleton]
  let x := (1 : E) ⊗ₜ[A] s
  let q := Ideal.Quotient.mk (Ideal.span {x})
  have hr : Set.range (comap q) = (basicOpen x : Set (PrimeSpectrum (E ⊗[A] B)))ᶜ := by
    rw [range_comap_of_surjective _ q Ideal.Quotient.mk_surjective, Ideal.mk_ker,zeroLocus_span]
    ext y
    simp [mem_zeroLocus]
  have emb := (isClosedEmbedding_comap_of_surjective _ q Ideal.Quotient.mk_surjective).isEmbedding
  change ringKrullDim ((E ⊗[A] B) ⧸ Ideal.span {x}) < n
  rw [← topologicalKrullDim_eq_ringKrullDim]
  exact lt_of_le_of_lt (emb.toHomeomorph.trans (Homeomorph.setCongr hr)).isInducing.topologicalKrullDim_le he
#print axioms restricted_from_field
end Q473Plus.Effect
