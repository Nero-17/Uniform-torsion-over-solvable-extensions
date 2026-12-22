import Mathlib
namespace Q473Plus.Effect.RelativeConstants
theorem smooth_at_bot (A B : Type) [CommRing A] [IsDomain A] [CommRing B] [IsDomain B]
    [Algebra A B] [Algebra.FiniteType A B] [CharZero (FractionRing A)]
    (inj : Function.Injective (algebraMap A B)) : Algebra.IsSmoothAt A (⊥ : Ideal B) := by
  have faith : FaithfulSMul A (FractionRing B) :=
    (faithfulSMul_iff_algebraMap_injective A (FractionRing B)).mpr
      ((IsFractionRing.injective B (FractionRing B)).comp inj)
  letI := FractionRing.liftAlgebra A (FractionRing B)
  letI := FractionRing.isScalarTower_liftAlgebra A (FractionRing B)
  have eb : Algebra.EssFiniteType B (FractionRing B) :=
    Algebra.EssFiniteType.of_isLocalization _ (nonZeroDivisors B)
  have ea := Algebra.EssFiniteType.comp A B (FractionRing B)
  have ef := Algebra.EssFiniteType.of_comp A (FractionRing A) (FractionRing B)
  have sa : Algebra.FormallySmooth A (FractionRing A) :=
    Algebra.FormallySmooth.of_isLocalization (nonZeroDivisors A)
  have sf : Algebra.FormallySmooth (FractionRing A) (FractionRing B) :=
    Algebra.FormallySmooth.of_perfectField
  have sb := Algebra.FormallySmooth.comp A (FractionRing A) (FractionRing B)
  have eq : nonZeroDivisors B = (⊥ : Ideal B).primeCompl := by
    ext b
    simp [mem_nonZeroDivisors_iff_ne_zero]
  have loc : IsLocalization (nonZeroDivisors B) (Localization.AtPrime (⊥ : Ideal B)) := by
    rw [eq]
    infer_instance
  exact Algebra.FormallySmooth.of_equiv
    ((IsLocalization.algEquiv (nonZeroDivisors B) (FractionRing B)
      (Localization.AtPrime (⊥ : Ideal B))).restrictScalars A)
#print axioms smooth_at_bot
end Q473Plus.Effect.RelativeConstants
