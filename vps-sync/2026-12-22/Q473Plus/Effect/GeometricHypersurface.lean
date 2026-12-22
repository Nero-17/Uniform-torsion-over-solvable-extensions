import Q473Plus.Effect.SpreadAbsolute
import Q473Plus.Effect.GeometricDomain
import Mathlib.RingTheory.TensorProduct.MvPolynomial
namespace Q473Plus.Effect.Atlas.Query
open AlgebraicGeometry MvPolynomial
open scoped TensorProduct
variable {k L J : Type} [Field k] [Field L] [Algebra k L] [Finite J]
set_option maxHeartbeats 1200000
theorem geometric_hypersurface (F : MvPolynomial J k) [IsAlgClosed L]
    (irr : Irreducible (MvPolynomial.map (algebraMap k L) F)) :
    GeometricallyIntegral (Spec.map (CommRingCat.ofHom
      (algebraMap k (MvPolynomial J k ⧸ Ideal.span {F})))) := by
  let e := (Algebra.TensorProduct.comm k (MvPolynomial J k) L).toRingEquiv.trans
    (MvPolynomial.algebraTensorAlgEquiv (σ := J) k L).toRingEquiv
  have eq : e (algebraMap (MvPolynomial J k) (MvPolynomial J k ⊗[k] L) F) =
      MvPolynomial.map (algebraMap k L) F := by
    change MvPolynomial.algebraTensorAlgEquiv k L ((1 : L) ⊗ₜ[k] F) = _
    rw [MvPolynomial.algebraTensorAlgEquiv_tmul,one_smul]
  have pr : Prime (algebraMap (MvPolynomial J k) (MvPolynomial J k ⊗[k] L) F) := by
    rw [← MulEquiv.prime_iff e.toMulEquiv]
    exact eq.symm ▸ irr.prime
  have dom : IsDomain ((MvPolynomial J k ⧸ Ideal.span {F}) ⊗[k] L) := by
    let q := Algebra.TensorProduct.quotientTensorEquiv (R := k) k L (MvPolynomial J k) (Ideal.span {F})
    have hi : (Ideal.map (algebraMap (MvPolynomial J k) (MvPolynomial J k ⊗[k] L))
        (Ideal.span {F})).IsPrime := by
      rw [Ideal.map_span,Set.image_singleton]
      exact (Ideal.span_singleton_prime pr.ne_zero).mpr pr
    exact Function.Injective.isDomain q q.injective
  exact Q473Plus.Dominance.geometric_integral_of_domain (Ω := L)
#print axioms geometric_hypersurface
theorem spread_geometric_hypersurface {A : Type} [CommRing A] [IsDomain A]
    (K Ω : Type) [Field K] [Algebra A K] [IsFractionRing A K]
    [Field Ω] [Algebra K Ω] [IsAlgClosed Ω]
    (F : MvPolynomial J A) (pos : 0 < F.totalDegree)
    (irr : Irreducible (MvPolynomial.map (algebraMap K Ω) (MvPolynomial.map (algebraMap A K) F))) :
    ∃ a : A, a ≠ 0 ∧ ∀ (E : Type) [Field E] (f : A →+* E), f a ≠ 0 →
      GeometricallyIntegral (Spec.map (CommRingCat.ofHom
        (algebraMap E (MvPolynomial J E ⧸ Ideal.span {MvPolynomial.map f F})))) := by
  obtain ⟨a,ha,sp⟩ := spread_absolute K Ω F pos irr
  refine ⟨a,ha,?_⟩
  intro E _ f hf
  exact geometric_hypersurface _ (sp E (AlgebraicClosure E) f hf)
#print axioms spread_geometric_hypersurface
end Q473Plus.Effect.Atlas.Query
