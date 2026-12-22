import Mathlib
open IntermediateField
open scoped IntermediateField.algebraAdjoinAdjoin
namespace Q473Plus.Effect.RelativeConstants
variable (K L : Type) [Field K] [Field L] [Algebra K L]
theorem finite_of_finite_normalization (A : Type) [CommRing A] [Algebra K A]
    [Algebra A L] [IsScalarTower K A L] [Algebra.FiniteType K A]
    [Module.Finite A (integralClosure A L)] : FiniteDimensional K (algebraicClosure K L) := by
  let T := (integralClosure A L).restrictScalars K
  have ft0 : Algebra.FiniteType K (integralClosure A L) :=
    Algebra.FiniteType.trans (inferInstance : Algebra.FiniteType K A)
      (inferInstance : Algebra.FiniteType A (integralClosure A L))
  have ft : Algebra.FiniteType K T := ft0
  let f : algebraicClosure K L →ₐ[K] T :=
    (algebraicClosure K L).val.codRestrict T (fun x =>
      (show IsIntegral K x.val from x.property).tower_top (A := A))
  exact finite_of_algHom_finiteType_of_isJacobsonRing f
variable [CharZero K] [Algebra.EssFiniteType K L]
theorem finite_relative_constants : FiniteDimensional K (algebraicClosure K L) := by
  classical
  obtain ⟨s,hs⟩ := exists_isTranscendenceBasis K L
  have fs := finite_of_isTranscendenceBasis hs
  let x : s → L := Subtype.val
  let A := Algebra.adjoin K (Set.range x)
  let E := IntermediateField.adjoin K (Set.range x)
  have ft : Algebra.FiniteType K A :=
    Algebra.FiniteType.of_surjective hs.1.aevalEquiv.toAlgHom hs.1.aevalEquiv.surjective
  have ic : IsIntegrallyClosed A := IsIntegrallyClosed.of_equiv hs.1.aevalEquiv.toRingEquiv
  have noeth : IsNoetherianRing A := Algebra.FiniteType.isNoetherianRing K A
  have alg : Algebra.IsAlgebraic E L := hs.isAlgebraic_field
  have ess : Algebra.EssFiniteType E L := Algebra.EssFiniteType.of_comp K E L
  have fin : FiniteDimensional E L := Algebra.finite_of_essFiniteType_of_isAlgebraic
  have norm : Module.Finite A (integralClosure A L) :=
    IsIntegralClosure.finite A E L (integralClosure A L)
  exact finite_of_finite_normalization K L A

theorem relative_constants_primitive :
    FiniteDimensional K (algebraicClosure K L) ∧
    Algebra.IsSeparable K (algebraicClosure K L) ∧
    algebraicClosure (algebraicClosure K L) L = ⊥ ∧
    ∃ z : algebraicClosure K L, K⟮z⟯ = ⊤ ∧ IsSeparable K z := by
  have fin := finite_relative_constants K L
  obtain ⟨z,hz⟩ := Field.exists_primitive_element K (algebraicClosure K L)
  exact ⟨fin,inferInstance,algebraicClosure.algebraicClosure_eq_bot K L,
    z,hz,Algebra.IsSeparable.isSeparable K z⟩
#print axioms relative_constants_primitive
end Q473Plus.Effect.RelativeConstants
