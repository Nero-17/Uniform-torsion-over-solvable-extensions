import Mathlib
import s04_1240_2_finite_local_injective_branch
import s04_1240_2_injective_local_flat_descent

open TensorProduct
namespace Q473.FF1240

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
set_option synthInstance.maxSize 4096

variable (R B : Type*) [CommRing R] [CommRing B] [Algebra R B]
  [Module.Flat B (B ⊗[R] B)]

private theorem flat_on_branch (A C : Type*) [CommRing A] [CommRing C]
    [Algebra R A] [Algebra R C] [Algebra A C] [IsScalarTower R A C]
    (f : B →ₐ[R] C) : Module.Flat C (C ⊗[A] (A ⊗[R] B)) := by
  letI : Algebra B C := f.toRingHom.toAlgebra
  letI : IsScalarTower R B C := IsScalarTower.of_algebraMap_eq fun r => (f.commutes r).symm
  let e := (AlgebraTensorModule.cancelBaseChange R A C C B).trans
    (AlgebraTensorModule.cancelBaseChange R B C C B).symm
  haveI : Module.Flat C (C ⊗[B] (B ⊗[R] B)) :=
    Module.Flat.baseChange B C (B ⊗[R] B)
  exact Module.Flat.of_linearEquiv e

variable [Module.Finite R B]

private theorem flat_at_local_domain (A : Type*) [CommRing A] [IsDomain A]
    [IsLocalRing A] [Algebra R A] [Module.Flat R A]
    (hinj : Function.Injective (algebraMap R B)) :
    Module.Flat A (A ⊗[R] B) := by
  let D := A ⊗[R] B
  have hi : Function.Injective (algebraMap A D) :=
    Algebra.TensorProduct.includeLeft_injective (S := R) (A := A) hinj
  obtain ⟨Q, hQ, _, hC, localC⟩ := finite_local_injective_branch A D hi
  let C := Localization.AtPrime Q
  letI : IsLocalHom (algebraMap A C) := localC
  letI : IsScalarTower R A C := by
    apply IsScalarTower.of_algebraMap_eq
    intro r
    rw [IsScalarTower.algebraMap_apply R D C, IsScalarTower.algebraMap_apply R A D,
      IsScalarTower.algebraMap_apply A D C]
  let f : B →ₐ[R] C :=
    (IsScalarTower.toAlgHom R D C).comp Algebra.TensorProduct.includeRight
  haveI : Module.Flat C (C ⊗[A] D) := flat_on_branch R B A C f
  exact (Q473.LocalFlatDescent.free_and_flat A C D hC).2

theorem domain_self_flat_descent [IsDomain R]
    (hinj : Function.Injective (algebraMap R B)) : Module.Flat R B := by
  apply Module.flat_of_isLocalized_maximal R B
    (fun P => Localization.AtPrime P ⊗[R] B)
    (fun P => TensorProduct.mk R (Localization.AtPrime P) B 1)
  intro P hP
  let A := Localization.AtPrime P
  haveI : Module.Flat R A := IsLocalization.flat A P.primeCompl
  haveI : Module.Flat A (A ⊗[R] B) := flat_at_local_domain R B A hinj
  exact Module.Flat.trans R A (A ⊗[R] B)

end Q473.FF1240

#print axioms Q473.FF1240.domain_self_flat_descent
