import Mathlib

open scoped TensorProduct
open CategoryTheory CategoryTheory.Limits

private theorem reducedFiniteEtale1240 {R A : Type*} [CommRing R] [CommRing A]
    [IsReduced R] (f : R →+* A) (hf : f.Finite) (he : f.Etale) : IsReduced A := by
  letI := f.toAlgebra
  haveI : Module.Finite R A := hf
  haveI : Algebra.Etale R A := he
  haveI : Module.FinitePresentation R A :=
    Module.FinitePresentation.of_finite_of_finitePresentation R A
  haveI : Module.Projective R A := Module.Flat.projective_of_finitePresentation
  constructor
  intro x hx
  by_contra h
  obtain ⟨d, hd⟩ := Module.Projective.exists_dual_ne_zero R h
  apply hd
  apply IsNilpotent.eq_zero
  rw [nilpotent_iff_mem_prime]
  intro P hP
  letI : P.IsPrime := hP
  haveI : IsReduced (P.ResidueField ⊗[R] A) :=
    Algebra.FormallyUnramified.isReduced_of_field P.ResidueField _
  have hz : (1 : P.ResidueField) ⊗ₜ[R] x = 0 :=
    (hx.map (Algebra.TensorProduct.includeRight (R := R) (A := P.ResidueField) (B := A))).eq_zero
  have hdz := congrArg (d.lTensor P.ResidueField) hz
  rw [LinearMap.lTensor_tmul, map_zero] at hdz
  have hval := congrArg (TensorProduct.rid R P.ResidueField) hdz
  rw [TensorProduct.rid_tmul, map_zero, Algebra.smul_def, mul_one] at hval
  exact Ideal.algebraMap_residueField_eq_zero.mp hval

namespace AlgebraicGeometry

private theorem reducedFiniteEtaleAffine1240 {S T : Scheme} (t : T ⟶ S)
    [IsAffine S] [IsReduced S] [IsFinite t] [Etale t] : IsReduced T := by
  haveI : IsAffine T := isAffine_of_isAffineHom t
  have he : t.appTop.hom.Etale := HasRingHomProperty.appTop (P := @Etale) t inferInstance
  haveI : _root_.IsReduced Γ(T, ⊤) :=
    reducedFiniteEtale1240 t.appTop.hom t.finite_appTop he
  exact isReduced_of_isAffine_isReduced T

set_option backward.isDefEq.respectTransparency false in
theorem finite_etale_reduced_1240 {S T : Scheme} (t : T ⟶ S)
    [IsReduced S] [IsFinite t] [Etale t] : IsReduced T := by
  apply +allowSynthFailures @IsReduced.of_openCover (𝒰 := S.affineCover.pullback₁ t)
  intro i
  haveI : IsReduced (S.affineCover.X i) := isReduced_of_isOpenImmersion (S.affineCover.f i)
  exact reducedFiniteEtaleAffine1240 (pullback.snd t (S.affineCover.f i))

end AlgebraicGeometry
