import Mathlib
namespace Q473Plus.Effect.RelativeConstants
private theorem lift_ft {R T U : Type} [CommRing R] [CommRing T] [CommRing U]
    [Algebra R U] [Algebra.FiniteType R U] (p : R →+* T) (j : T →+* U)
    (e : algebraMap R U = j.comp p) :
    letI := j.toAlgebra
    Algebra.FiniteType T U := by
  let := p.toAlgebra
  let := j.toAlgebra
  have st : IsScalarTower R T U := IsScalarTower.of_algebraMap_eq' e
  exact Algebra.FiniteType.of_restrictScalars_finiteType R T U

theorem adjoin_lift_finite {R S : Type} [CommRing R] [CommRing S] [Algebra R S]
    [Algebra.FiniteType R S] (r : R) (s : S) (q : Polynomial (Localization.Away r))
    (i : Localization.Away r →+* Localization.Away s)
    (hi : i.comp (algebraMap R _) = (algebraMap S _).comp (algebraMap R S))
    (w : Localization.Away s) (h : q.eval₂ i w = 0) :
    letI := (AdjoinRoot.lift i w h).toAlgebra
    Algebra.FiniteType (AdjoinRoot q) (Localization.Away s) := by
  have ft : Algebra.FiniteType R (Localization.Away s) :=
    Algebra.FiniteType.trans (inferInstance : Algebra.FiniteType R S) inferInstance
  refine lift_ft ((AdjoinRoot.of q).comp (algebraMap R (Localization.Away r))) (AdjoinRoot.lift i w h) ?_
  ext x
  rw [RingHom.comp_apply, RingHom.comp_apply, AdjoinRoot.lift_of,
    IsScalarTower.algebraMap_apply R S (Localization.Away s)]
  exact (DFunLike.congr_fun hi x).symm
#print axioms adjoin_lift_finite
end Q473Plus.Effect.RelativeConstants
