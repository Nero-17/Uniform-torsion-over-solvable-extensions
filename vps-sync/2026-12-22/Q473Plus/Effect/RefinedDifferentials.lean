import Q473Plus.Effect.SmoothRefinement
namespace Q473Plus.Effect.Payload
open AlgebraicGeometry CategoryTheory Module KaehlerDifferential
noncomputable section
variable {K R : Type} [Field K] [CommRing R] [Algebra K R] [IsDomain R]
  (F : Type) [Field F] [Algebra K F] [Algebra R F]
  [IsScalarTower K R F] [IsFractionRing R F]

def refinedDifferentials (K R F : Type) [Field K] [CommRing R] [Field F]
    [Algebra K R] [Algebra K F] [Algebra R F] (r : R) : Prop :=
  ∃ (_ : Algebra (Localization.Away r) F) (_ : IsScalarTower R (Localization.Away r) F)
    (_ : IsScalarTower K (Localization.Away r) F) (_ : IsFractionRing (Localization.Away r) F)
    (ι σ : Type) (_ : Finite σ) (_ : Finite ι)
    (P : Algebra.SubmersivePresentation K (Localization.Away r) ι σ)
    (e : ((Set.range P.map)ᶜ : Set ι) ≃ Fin (finrank F (KaehlerDifferential K F))),
    ∀ i, genericChartBasis P e F i = D K F (algebraMap (Localization.Away r) F (P.val (e.symm i)))

theorem refined_differentials (r : R) (hr : r ≠ 0)
    [Algebra.IsStandardSmooth K (Localization.Away r)] : refinedDifferentials K R F r := by
  have hu : IsUnit (algebraMap R F r) :=
    isUnit_iff_ne_zero.mpr ((map_ne_zero_iff _ (IsFractionRing.injective R F)).mpr hr)
  let f : Localization.Away r →+* F := IsLocalization.Away.lift r hu
  let _ := f.toAlgebra
  have tower : IsScalarTower R (Localization.Away r) F :=
    IsScalarTower.of_algebraMap_eq fun a => (IsLocalization.Away.lift_eq r hu a).symm
  have towerK : IsScalarTower K (Localization.Away r) F :=
    IsScalarTower.of_algebraMap_eq fun a => by
      rw [IsScalarTower.algebraMap_apply K R F, IsScalarTower.algebraMap_apply K R (Localization.Away r)]
      exact IsScalarTower.algebraMap_apply R (Localization.Away r) F _
  have frac := IsFractionRing.isFractionRing_of_isDomain_of_isLocalization
    (Submonoid.powers r) (Localization.Away r) F
  exact ⟨f.toAlgebra,tower,towerK,frac,standard_generic_basis (R := Localization.Away r) (K := K) F⟩

theorem smooth_generic_refinement {X : Scheme.{0}} (π : X ⟶ Spec (CommRingCat.of K))
    [Smooth π] (j : Spec (CommRingCat.of R) ⟶ X) [IsOpenImmersion j]
    (base : j ≫ π = Spec.map (CommRingCat.ofHom (algebraMap K R))) :
    ∃ t : Finset R, Ideal.span (t : Set R) = ⊤ ∧
      ∀ r ∈ t, r ≠ 0 ∧ refinedDifferentials K R F r := by
  obtain ⟨t,cover,std⟩ := smooth_affine_refinement π j base
  refine ⟨t,cover,?_⟩
  intro r hr
  obtain ⟨nz,s⟩ := std r hr
  exact ⟨nz,refined_differentials F r nz⟩
end
end Q473Plus.Effect.Payload

