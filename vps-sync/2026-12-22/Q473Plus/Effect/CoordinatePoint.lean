import Q473Plus.Effect.AllCoordinates
import Q473Plus.Effect.Rechart
namespace Q473Plus.Effect.Payload
open CategoryTheory AlgebraicGeometry HomogeneousLocalization
noncomputable section
attribute [local instance] MvPolynomial.gradedAlgebra
variable {I Ω : Type} [Field Ω]
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false

theorem coordinate_evaluation (x : I → Ω) (i : I) (hi : x i = 1) :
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

private theorem point_of_ratio (y : Spec (CommRingCat.of Ω) ⟶ projective I)
    (i : I) (hy : ⊤ ≤ y ⁻¹ᵁ coordOpen i) :
    hasCoordinates y (fun a => chartScalar y hy (coordRatio a i)) := by
  let k : live y := ⟨i,⟨⟨IsLocalRing.closedPoint Ω,hy (show IsLocalRing.closedPoint Ω ∈
    (⊤ : (Spec (CommRingCat.of Ω)).Opens) from trivial)⟩⟩⟩
  let m := 𝟙 (Spec (CommRingCat.of Ω))
  have hk : ⊤ ≤ m ⁻¹ᵁ projectiveOpen y k := hy
  have hh := all_coordinates y m k hk
  have eq (z : Spec (CommRingCat.of Ω) ⟶ projective I) (ez : m ≫ y = z)
      (hz : ⊤ ≤ z ⁻¹ᵁ coordOpen i) :
      hasCoordinates z (fun a => chartScalar z hz (coordRatio a i)) := by
    subst z
    have e := Scheme.Hom.appLE_comp_appLE m y (coordOpen i) (y ⁻¹ᵁ coordOpen i) ⊤ le_rfl hk
    rw [Scheme.Hom.appLE_eq_app] at e
    unfold chartScalar
    rw [← e]
    exact hh
  exact eq y (Category.id_comp y) hy

theorem coordinate_point (x : I → Ω) (i : I) (hi : x i = 1) :
    ∃ y : Spec (CommRingCat.of Ω) ⟶ projective I, hasCoordinates y x := by
  obtain ⟨f,hf⟩ := coordinate_evaluation x i hi
  let j := rechart (coord_affine i) (RingEquiv.refl _)
  have hj : ⊤ ≤ j ⁻¹ᵁ coordOpen i := by
    have a := (j.preimage_image_eq ⊤).ge
    exact a.trans ((TopologicalSpace.Opens.map j.base).map
      (homOfLE (show j ''ᵁ ⊤ ≤ coordOpen i from (rechart_range (coord_affine i) (RingEquiv.refl _)).le))).le
  let y := Spec.map (CommRingCat.ofHom f) ≫ j
  have hy : ⊤ ≤ y ⁻¹ᵁ coordOpen i := fun z _ => hj (show Spec.map (CommRingCat.ofHom f) z ∈
    (⊤ : (Spec Γ(projective I,coordOpen i)).Opens) from trivial)
  have hh := point_of_ratio y i hy
  have eq : (fun a => chartScalar y hy (coordRatio a i)) = x := by
    funext a
    have v : f (chartScalar j hj (coordRatio a i)) = chartScalar y hy (coordRatio a i) := by
      let m := Spec.map (CommRingCat.ofHom f)
      have e := Scheme.Hom.appLE_comp_appLE m j (coordOpen i) ⊤ ⊤ hj le_rfl
      rw [show m.appLE ⊤ ⊤ le_rfl = m.appTop from m.appLE_eq_app] at e
      have eq := congrArg (fun k => k ≫ (Scheme.ΓSpecIso (.of Ω)).hom) e
      unfold m at eq
      rw [Category.assoc,Scheme.ΓSpecIso_naturality] at eq
      exact ConcreteCategory.congr_hom eq (coordRatio a i)
    have hr : chartScalar j hj (coordRatio a i) = coordRatio a i :=
      ConcreteCategory.congr_hom (rechart_app (coord_affine i) (RingEquiv.refl _) hj) _
    rw [hr,hf] at v
    exact v.symm
  rw [eq] at hh
  exact ⟨y,hh⟩
end
end Q473Plus.Effect.Payload
