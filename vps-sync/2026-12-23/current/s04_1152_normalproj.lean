import Mathlib

namespace Q473.NormalProj1152
open Polynomial

theorem bijective_of_purelyInseparable
    (A B K F : Type*) [CommRing A] [IsDomain A] [CharZero A] [IsIntegrallyClosed A]
    [CommRing B] [IsDomain B] [Algebra A B] [Module.Finite A B]
    [Field K] [Field F] [Algebra A K] [IsFractionRing A K]
    [Algebra B F] [IsFractionRing B F] [Algebra A F] [IsScalarTower A B F]
    [Algebra K F] [IsScalarTower A K F] [IsPurelyInseparable K F]
    (hinj : Function.Injective (algebraMap A B)) :
    Function.Bijective (algebraMap A B) := by
  letI : CharZero K := charZero_of_injective_algebraMap (IsFractionRing.injective A K)
  refine ⟨hinj, ?_⟩
  intro b
  obtain ⟨x, hx⟩ := IsPurelyInseparable.surjective_algebraMap_of_isSeparable K F
    (algebraMap B F b)
  let j := IsScalarTower.toAlgHom A K F
  let i := IsScalarTower.toAlgHom A B F
  have he : j x = i b := hx
  have hi : IsIntegral A x := by
    apply (isIntegral_algHom_iff j j.injective).mp
    rw [he]
    exact (isIntegral_algHom_iff i (IsFractionRing.injective B F)).mpr
      (Algebra.IsIntegral.isIntegral (R := A) b)
  obtain ⟨a, ha⟩ := IsIntegrallyClosed.algebraMap_eq_of_integral hi
  refine ⟨a, IsFractionRing.injective B F ?_⟩
  rw [← IsScalarTower.algebraMap_apply A B F, IsScalarTower.algebraMap_apply A K F, ha, hx]

#print axioms bijective_of_purelyInseparable
end Q473.NormalProj1152
