import Mathlib
namespace Q473Plus.Effect.RelativeConstants
open scoped TensorProduct
theorem equation_fiber {A J : Type} [CommRing A] (E : Type) [Field E] [Algebra A E]
    (G : MvPolynomial J A) :
    Nonempty ((E ⊗[A] (MvPolynomial J A ⧸ Ideal.span {G})) ≃ₐ[E]
      (MvPolynomial J E ⧸ Ideal.span {MvPolynomial.map (algebraMap A E) G})) := by
  refine ⟨(Algebra.TensorProduct.tensorQuotientEquiv (R := A) E (MvPolynomial J A) E
    (Ideal.span {G})).trans (Ideal.quotientEquivAlg _ _ (MvPolynomial.algebraTensorAlgEquiv A E) ?_)⟩
  rw [Ideal.map_span, Set.image_singleton, Ideal.map_span, Set.image_singleton]
  change _ = Ideal.span {(MvPolynomial.algebraTensorAlgEquiv A E) ((1 : E) ⊗ₜ[A] G)}
  rw [MvPolynomial.algebraTensorAlgEquiv_tmul, one_smul]
#print axioms equation_fiber
end Q473Plus.Effect.RelativeConstants
