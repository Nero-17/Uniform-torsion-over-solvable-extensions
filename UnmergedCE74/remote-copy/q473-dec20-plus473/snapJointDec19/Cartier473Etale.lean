import Mathlib

open scoped TensorProduct

namespace Cartier473

theorem reduced_of_etale (R A : Type*) [CommRing R] [IsDomain R] [CommRing A]
    [Algebra R A] [Algebra.Etale R A] : IsReduced A := by
  letI : IsReduced (FractionRing R ⊗[R] A) :=
    Algebra.FormallyUnramified.isReduced_of_field (FractionRing R) _
  let f : A →ₐ[R] FractionRing R ⊗[R] A := Algebra.TensorProduct.includeRight
  have hf : Function.Injective f := by
    exact Algebra.TensorProduct.includeRight_injective (IsFractionRing.injective R (FractionRing R))
  constructor
  intro x hx
  exact hf ((hx.map f).eq_zero.trans (map_zero f).symm)

end Cartier473
