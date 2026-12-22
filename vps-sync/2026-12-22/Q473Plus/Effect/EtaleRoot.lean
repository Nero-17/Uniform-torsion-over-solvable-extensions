import Mathlib
namespace Q473Plus.Effect.RelativeConstants
open Polynomial Algebra

theorem adjoinRoot_etale {R : Type} [CommRing R] (q : Polynomial R)
    (monic : q.Monic) (sep : q.Separable) : Algebra.Etale R (AdjoinRoot q) := by
  obtain ⟨u,v,h⟩ := (separable_def q).mp sep
  let P : StandardEtalePair R := ⟨q,monic,1,v,u,0,by
    rw [pow_zero,mul_comm (derivative q),mul_comm q,add_comm]
    exact h⟩
  have away : IsUnit (AdjoinRoot.mk P.f P.g) := by
    change IsUnit (AdjoinRoot.mk q 1)
    rw [map_one]
    exact isUnit_one
  let : IsLocalization.Away (AdjoinRoot.mk P.f P.g) (AdjoinRoot P.f) :=
    IsLocalization.away_of_isUnit_of_bijective _ away (Equiv.refl _).bijective
  let e := IsLocalization.algEquiv (Submonoid.powers (AdjoinRoot.mk P.f P.g))
    (Localization.Away (AdjoinRoot.mk P.f P.g)) (AdjoinRoot P.f)
  exact Algebra.Etale.of_equiv (P.equivAwayAdjoinRoot.trans (e.restrictScalars R))

#print axioms adjoinRoot_etale
end Q473Plus.Effect.RelativeConstants
