import Mathlib
namespace Q473Plus.Effect.RelativeConstants
open scoped TensorProduct
set_option maxHeartbeats 1200000

private theorem etale_reduced_over_domain (R S : Type) [CommRing R] [IsDomain R]
    [CommRing S] [Algebra R S] [Algebra.Etale R S] : IsReduced S := by
  let K := FractionRing R
  have : IsReduced (K ⊗[R] S) := Algebra.FormallyUnramified.isReduced_of_field K _
  exact isReduced_of_injective (Algebra.TensorProduct.includeRight : S →ₐ[R] K ⊗[R] S)
    (Algebra.TensorProduct.includeRight_injective (IsFractionRing.injective R K))

theorem smooth_field_fiber (n : ℕ) (A B E : Type) [CommRing A] [CommRing B] [Algebra A B]
    [Algebra.IsStandardSmoothOfRelativeDimension n A B] [Field E] [Algebra A E] :
    Algebra.IsStandardSmoothOfRelativeDimension n E (E ⊗[A] B) ∧ IsReduced (E ⊗[A] B) := by
  refine ⟨inferInstance,?_⟩
  obtain ⟨g,hg⟩ := Algebra.IsStandardSmoothOfRelativeDimension.exists_etale_mvPolynomial n E (E ⊗[A] B)
  let : Algebra (MvPolynomial (Fin n) E) (E ⊗[A] B) := g.toRingHom.toAlgebra
  have : Algebra.Etale (MvPolynomial (Fin n) E) (E ⊗[A] B) := hg
  exact etale_reduced_over_domain (MvPolynomial (Fin n) E) (E ⊗[A] B)

#print axioms smooth_field_fiber
end Q473Plus.Effect.RelativeConstants
