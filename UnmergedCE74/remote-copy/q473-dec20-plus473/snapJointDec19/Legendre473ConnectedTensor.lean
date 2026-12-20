import Legendre473GlueBase

noncomputable section
namespace Q473.Legendre473
open MvPolynomial
open scoped TensorProduct

set_option maxHeartbeats 1500000 in
def chartTensorEquiv (K : Type*) [Field K] [Algebra ℚ K] (b : Bool) :
    (K ⊗[ℚ] Chart b) ≃+*
      (MvPolynomial (Fin 2) K ⧸ Ideal.span {MvPolynomial.map (algebraMap ℚ K) (equation b)}) := by
  refine (Algebra.TensorProduct.tensorQuotientEquiv (R := ℚ) K
    (MvPolynomial (Fin 2) ℚ) K (Ideal.span {equation b})).toRingEquiv.trans ?_
  refine Ideal.quotientEquiv _ _ (MvPolynomial.algebraTensorAlgEquiv (σ := Fin 2) ℚ K).toRingEquiv ?_
  rw [Ideal.map_span, Set.image_singleton, Ideal.map_span, Set.image_singleton]
  change _ = Ideal.span {(MvPolynomial.algebraTensorAlgEquiv ℚ K ((1 : K) ⊗ₜ[ℚ] equation b))}
  rw [MvPolynomial.algebraTensorAlgEquiv_tmul, one_smul]

end Q473.Legendre473
