import Mathlib

namespace Q473StrataClosure
set_option maxHeartbeats 3000000
set_option synthInstance.maxSize 4000

/-- CE74 943–946. Normalize over the polynomial algebra so that no
normality hypothesis on the original affine chart is required. -/
theorem constantsOnAffineCharZero (F A K : Type*) [Field F] [CharZero F]
    [CommRing A] [IsDomain A] [Field K] [Algebra F A] [Algebra F K]
    [Algebra A K] [IsScalarTower F A K] [IsFractionRing A K]
    [Algebra.FiniteType F A] : FiniteDimensional F (algebraicClosure F K) := by
  obtain ⟨n, g, hg, hfin⟩ := exists_finite_inj_algHom_of_fg F A
  let R := MvPolynomial (Fin n) F
  letI : Algebra R A := g.toRingHom.toAlgebra
  letI : Module.Finite R A := hfin
  letI : IsScalarTower F R A := IsScalarTower.of_algebraMap_eq fun x => (g.commutes x).symm
  letI : Algebra R K := ((algebraMap A K).comp g.toRingHom).toAlgebra
  letI : IsScalarTower R A K := IsScalarTower.of_algebraMap_eq fun _ => rfl
  letI : IsScalarTower F R K := IsScalarTower.of_algebraMap_eq fun x => by
    rw [IsScalarTower.algebraMap_apply F A K, IsScalarTower.algebraMap_apply F R A,
      IsScalarTower.algebraMap_apply R A K]
  have hi : Function.Injective (algebraMap R K) := (IsFractionRing.injective A K).comp hg
  letI : Algebra (FractionRing R) K := (IsFractionRing.lift hi).toAlgebra
  letI : IsScalarTower R (FractionRing R) K := IsScalarTower.of_algebraMap_eq fun x =>
    (IsFractionRing.lift_algebraMap hi x).symm
  haveI : Algebra.IsAlgebraic (FractionRing R) K := by
    constructor
    intro x
    obtain ⟨a, b, _, h⟩ := IsFractionRing.div_surjective A x
    rw [← h]
    have alg (c : A) : algebraMap A K c ∈ algebraicClosure (FractionRing R) K := by
      apply mem_algebraicClosure_iff'.mpr
      have hc : IsIntegral R (algebraMap A K c) :=
        (Algebra.IsIntegral.isIntegral (R := R) c).map (IsScalarTower.toAlgHom R A K)
      exact hc.tower_top
    exact mem_algebraicClosure_iff.mp (div_mem (alg a) (alg b))
  haveI : Algebra.EssFiniteType A K :=
    Algebra.EssFiniteType.of_isLocalization _ (nonZeroDivisors A)
  haveI : Algebra.EssFiniteType R K := Algebra.EssFiniteType.comp R A K
  haveI : Algebra.EssFiniteType (FractionRing R) K := Algebra.EssFiniteType.of_comp R _ _
  haveI : FiniteDimensional (FractionRing R) K :=
    Algebra.finite_of_essFiniteType_of_isAlgebraic
  haveI : Module.Finite R (integralClosure R K) :=
    IsIntegralClosure.finite R (FractionRing R) K _
  let S := (integralClosure R K).restrictScalars F
  haveI : Algebra.FiniteType F S := by
    letI : Algebra R S := (inferInstance : Algebra R (integralClosure R K))
    letI : IsScalarTower F R S := IsScalarTower.of_algebraMap_eq fun x => by
      apply Subtype.ext
      exact IsScalarTower.algebraMap_apply F R K x
    letI : Module.Finite R S := (inferInstance : Module.Finite R (integralClosure R K))
    exact Algebra.FiniteType.trans (R := F) (S := R) (A := S) inferInstance inferInstance
  have h : (algebraicClosure F K).toSubalgebra ≤ S := by
    intro x hx
    exact (show IsIntegral F x from mem_algebraicClosure_iff'.mp hx).tower_top (A := R)
  exact finite_of_algHom_finiteType_of_isJacobsonRing
    (Subalgebra.inclusion h : (algebraicClosure F K) →ₐ[F] S)

end Q473StrataClosure


