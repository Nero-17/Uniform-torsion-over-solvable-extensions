import Q473.CountBridge.ConstantModel
import Q473.CountBridge.ConstantDenominator

open scoped nonZeroDivisors
namespace Q473.CountBridge

universe u

/-- Separate the relative constant field over a principal open. -/
theorem constant_tower (A R : Type u) [CommRing A] [CommRing R] [IsDomain A]
    [IsDomain R] [Algebra A R] [Algebra.FiniteType A R] [CharZero A]
    (inj : Function.Injective (algebraMap A R)) :
    ∃ (u : R) (D B C K : Type u) (_ : CommRing D) (_ : CommRing B) (_ : Field C)
      (_ : Field K) (_ : IsDomain B) (_ : IsDomain D) (_ : CharZero C)
      (_ : Algebra R D) (_ : Algebra A B) (_ : Algebra B D) (_ : Algebra B C)
      (_ : Algebra B K) (_ : Algebra C K) (_ : IsScalarTower B C K)
      (f : D →ₐ[B] K),
      IsLocalization.Away u D ∧ Module.Finite A B ∧ IsFractionRing B C ∧
      (algebraMap R D).comp (algebraMap A R) = (algebraMap B D).comp (algebraMap A B) ∧
      Function.Injective (algebraMap B D) ∧ Function.Injective f ∧ algebraicClosure C K = ⊥ := by
  let k := FractionRing A
  let K := FractionRing R
  have iK : Function.Injective (algebraMap A K) := by
    rw [IsScalarTower.algebraMap_eq A R K]
    exact (IsFractionRing.injective R K).comp inj
  let : Algebra k K := (IsFractionRing.lift iK).toAlgebra
  have : IsScalarTower A k K := IsScalarTower.of_algebraMap_eq
    (fun x => (IsFractionRing.lift_algebraMap iK x).symm)
  have : Algebra.EssFiniteType R K := Algebra.EssFiniteType.of_isLocalization K R⁰
  have : Algebra.EssFiniteType A K := Algebra.EssFiniteType.comp A R K
  have : Algebra.EssFiniteType k K := Algebra.EssFiniteType.of_comp A k K
  let C := algebraicClosure k K
  let : Algebra A C := ((algebraMap k C).comp (algebraMap A k)).toAlgebra
  have : IsScalarTower A C K := IsScalarTower.of_algebraMap_eq
    (fun a => IsScalarTower.algebraMap_apply A k K a)
  obtain ⟨B, hB, hC, hrel⟩ := relative_constant_model A k K
  let : Algebra B K := ((algebraMap C K).comp (algebraMap B C)).toAlgebra
  have : IsScalarTower B C K := IsScalarTower.of_algebraMap_eq' rfl
  let i : B →ₐ[A] K := ⟨algebraMap B K, fun a => (IsScalarTower.algebraMap_apply A C K a).symm⟩
  have hi : Function.Injective i := (algebraMap C K).injective.comp (IsFractionRing.injective B C)
  obtain ⟨u, hu⟩ := finite_common_denominator (R := R) i
  let D := Localization.subalgebra K (Submonoid.powers u.val)
    (powers_le_nonZeroDivisors_of_noZeroDivisors (nonZeroDivisors.ne_zero u.property))
  let : Algebra B D := (i.toRingHom.codRestrict D (fun b => hu b)).toAlgebra
  have : IsScalarTower B D K := IsScalarTower.of_algebraMap_eq' rfl
  have hD : Function.Injective (algebraMap D K) := IsFractionRing.injective D K
  refine ⟨u, D, B, C, K, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    IsScalarTower.toAlgHom B D K, inferInstance, hB, hC, ?_, ?_, hD, hrel⟩
  · ext a
    apply hD
    change algebraMap R K (algebraMap A R a) = i (algebraMap A B a)
    rw [i.commutes, ← IsScalarTower.algebraMap_apply A R K]
  · exact fun b c e => hi (congrArg (algebraMap D K) e)

end Q473.CountBridge
