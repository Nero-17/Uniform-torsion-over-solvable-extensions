import Q473Plus.Effect.GeometricHypersurface
namespace Q473Plus.Effect.Atlas.Query
open scoped TensorProduct
set_option maxHeartbeats 1200000

theorem irreducible_of_tensor_domain {k L J : Type} [Field k] [Field L] [Algebra k L]
    (F : MvPolynomial J k) (nz : F ≠ 0)
    [IsDomain ((MvPolynomial J k ⧸ Ideal.span {F}) ⊗[k] L)] :
    Irreducible (MvPolynomial.map (algebraMap k L) F) := by
  let e := (Algebra.TensorProduct.comm k (MvPolynomial J k) L).toRingEquiv.trans
    (MvPolynomial.algebraTensorAlgEquiv (σ := J) k L).toRingEquiv
  have eq : e (algebraMap (MvPolynomial J k) (MvPolynomial J k ⊗[k] L) F) =
      MvPolynomial.map (algebraMap k L) F := by
    change MvPolynomial.algebraTensorAlgEquiv k L ((1 : L) ⊗ₜ[k] F) = _
    rw [MvPolynomial.algebraTensorAlgEquiv_tmul,one_smul]
  have nonzero : algebraMap (MvPolynomial J k) (MvPolynomial J k ⊗[k] L) F ≠ 0 := by
    intro h
    rw [h,map_zero] at eq
    exact nz (MvPolynomial.map_injective (algebraMap k L) (algebraMap k L).injective
      (eq.symm.trans (map_zero _).symm))
  let q := Algebra.TensorProduct.quotientTensorEquiv (R := k) k L (MvPolynomial J k) (Ideal.span {F})
  have hi : (Ideal.map (algebraMap (MvPolynomial J k) (MvPolynomial J k ⊗[k] L))
      (Ideal.span {F})).IsPrime := by
    apply (Ideal.Quotient.isDomain_iff_prime _).mp
    exact Function.Injective.isDomain q.symm q.symm.injective
  rw [Ideal.map_span,Set.image_singleton] at hi
  apply Prime.irreducible
  rw [← eq]
  exact (MulEquiv.prime_iff e.toMulEquiv).mpr ((Ideal.span_singleton_prime nonzero).mp hi)

#print axioms irreducible_of_tensor_domain
end Q473Plus.Effect.Atlas.Query
