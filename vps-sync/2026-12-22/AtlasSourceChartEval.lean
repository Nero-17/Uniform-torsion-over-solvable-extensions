import Q473Plus.Effect.AllCoordinates
import Q473Plus.Effect.Rechart
namespace Q473Plus.Effect.Payload
open CategoryTheory AlgebraicGeometry HomogeneousLocalization
noncomputable section
attribute [local instance] MvPolynomial.gradedAlgebra
variable {I Ω : Type} [CommRing Ω]
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false

theorem sourceChartEvaluation (x : I → Ω) (i : I) (hi : x i = 1) :
    ∃ f : Γ(projective I,coordOpen i) →+* Ω, ∀ j, f (coordRatio j i) = x j := by
  let ev := (MvPolynomial.aeval (R := ℤ) x).toRingHom
  have he (j : I) : ev (MvPolynomial.X j) = x j := MvPolynomial.aeval_X _ _
  let s := MvPolynomial.X (R := ℤ) i
  have hu : ∀ y : Submonoid.powers s, IsUnit (ev y.val) := by
    rintro ⟨_,n,rfl⟩
    simp [map_pow,s,he,hi]
  let e := Proj.basicOpenIsoAway (grading I) s (MvPolynomial.isHomogeneous_X ℤ i) (by decide)
  let f : Localization.Away s →+* Ω := IsLocalization.lift hu
  let g := algebraMap (HomogeneousLocalization.Away (grading I) s) (Localization.Away s)
  refine ⟨(f.comp g).comp e.inv.hom,fun j => ?_⟩
  have h (a : HomogeneousLocalization.Away (grading I) s) :
      e.inv.hom (Proj.awayToSection (grading I) s a) = a :=
    ConcreteCategory.congr_hom e.hom_inv_id a
  rw [RingHom.comp_apply,coordRatio,h,RingHom.comp_apply]
  unfold g f
  rw [HomogeneousLocalization.algebraMap_apply,val_mk,Localization.mk_eq_mk',
    IsLocalization.lift_mk'_spec]
  change ev (MvPolynomial.X j) = ev (MvPolynomial.X i) * x j
  rw [he,he,hi,one_mul]

open CategoryTheory.Limits
theorem sourceChartImmersion {U B V P : Scheme.{0}} (d : U ⟶ B) (g : U ⟶ V) (j : V ⟶ P)
    [IsOpenImmersion j]
    [IsClosedImmersion (pullback.lift (prod.lift d (g ≫ j)) g
      (prod.lift_snd d (g ≫ j)) : U ⟶ pullback (prod.snd : B ⨯ P ⟶ P) j)] :
    IsImmersion (prod.lift d (g ≫ j)) := by
  let l : U ⟶ pullback (prod.snd : B ⨯ P ⟶ P) j :=
    pullback.lift (prod.lift d (g ≫ j)) g (prod.lift_snd d (g ≫ j))
  have h : l ≫ pullback.fst _ _ = prod.lift d (g ≫ j) := pullback.lift_fst _ _ _
  rw [← h]
  infer_instance
#print axioms sourceChartEvaluation
#print axioms sourceChartImmersion
end
end Q473Plus.Effect.Payload