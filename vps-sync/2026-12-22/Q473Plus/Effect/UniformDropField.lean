import Q473Plus.Effect.UniformDrop
namespace Q473Plus.Effect
open PrimeSpectrum
open scoped TensorProduct

private theorem complement_dim_quot (R : Type) [CommRing R] (x : R) :
    topologicalKrullDim ↥((basicOpen x : Set (PrimeSpectrum R))ᶜ) =
      ringKrullDim (R ⧸ Ideal.span {x}) := by
  let q := Ideal.Quotient.mk (Ideal.span ({x} : Set R))
  have hr : Set.range (comap q) = (basicOpen x : Set (PrimeSpectrum R))ᶜ := by
    rw [range_comap_of_surjective _ q Ideal.Quotient.mk_surjective, Ideal.mk_ker,zeroLocus_span]
    ext p
    simp [mem_zeroLocus]
  let e := (isClosedEmbedding_comap_of_surjective _ q Ideal.Quotient.mk_surjective).isEmbedding.toHomeomorph
  exact (IsHomeomorph.topologicalKrullDim_eq _ (e.trans (Homeomorph.setCongr hr)).symm.isHomeomorph).trans
    (topologicalKrullDim_eq_ringKrullDim _)

theorem uniform_drop_field (A K B : Type) [CommRing A] [IsDomain A] [Field K] [Algebra A K]
    [IsFractionRing A K] [CommRing B] [IsDomain B] [Algebra A B] [Algebra.FiniteType A B]
    (inj : Function.Injective (algebraMap A B)) (b : B) (hb : b ≠ 0) (r : A) (hr : r ≠ 0) :
    ∃ a : A, a ≠ 0 ∧ r ∣ a ∧ ∀ (E : Type) [Field E] [Algebra A E], algebraMap A E a ≠ 0 →
      topologicalKrullDim ↥((basicOpen ((1 : E) ⊗ₜ[A] b) : Set (PrimeSpectrum (E ⊗[A] B)))ᶜ) <
      ringKrullDim (B ⊗[A] K) := by
  obtain ⟨s,hs,bd⟩ := spread_dimension A K (B ⧸ Ideal.span {b})
  refine ⟨r*s,mul_ne_zero hr hs,dvd_mul_right _ _,?_⟩
  intro E _ _ he
  have se : algebraMap A E s ≠ 0 := fun h => he (by rw [map_mul,h,mul_zero])
  have le := bd E se
  rw [ringKrullDim_eq_of_ringEquiv
    (Algebra.TensorProduct.tensorQuotientEquiv (R := A) E B E (Ideal.span {b})).toRingEquiv,
    Ideal.map_span,Set.image_singleton] at le
  rw [complement_dim_quot]
  exact lt_of_le_of_lt le (RelativeConstants.principal_generic_drop A K B inj b hb)

#print axioms uniform_drop_field
end Q473Plus.Effect
