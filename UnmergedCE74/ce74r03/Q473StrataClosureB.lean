import Mathlib

namespace Q473StrataClosure

variable (F A K : Type*) [Field F] [CommRing A] [IsDomain A] [Field K]
  [Algebra F A] [Algebra F K] [Algebra A K] [IsScalarTower F A K]
  [IsFractionRing A K] [Algebra.FiniteType F A] [IsIntegrallyClosed A]

include A in
theorem constantsOnNormalAffine :
    FiniteDimensional F (algebraicClosure F K) := by
  let i := IsScalarTower.toAlgHom F A K
  let e := AlgEquiv.ofInjective i (IsFractionRing.injective A K)
  have h : (algebraicClosure F K).toSubalgebra ≤ i.range := by
    intro x hx
    have hx' : IsIntegral F x := mem_algebraicClosure_iff'.mp hx
    exact IsIntegrallyClosed.algebraMap_eq_of_integral
      (show IsIntegral A x from hx'.tower_top)
  exact finite_of_algHom_finiteType_of_isJacobsonRing
    (e.symm.toAlgHom.comp (Subalgebra.inclusion h) :
      (algebraicClosure F K) →ₐ[F] A)

include A in
theorem degreeBoundOnNormalAffine :
    ∃ N : ℕ, ∀ D : IntermediateField F K, FiniteDimensional F D →
      Module.finrank F D ≤ N := by
  let := constantsOnNormalAffine F A K
  refine ⟨Module.finrank F (algebraicClosure F K), ?_⟩
  intro D hD
  let j := IntermediateField.inclusion (le_algebraicClosure F K D)
  exact LinearMap.finrank_le_finrank_of_injective (show Function.Injective j.toLinearMap from j.injective)

end Q473StrataClosure

