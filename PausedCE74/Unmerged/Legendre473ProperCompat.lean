import Legendre473ProperMap
import Legendre473GlueScheme
import Legendre473ProperBoth
import Legendre473ProperFraction

noncomputable section
namespace Q473.Legendre473
open AlgebraicGeometry CategoryTheory HomogeneousLocalization MvPolynomial
open Q473Plus.Effect.RankTables
attribute [local instance] MvPolynomial.gradedAlgebra
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000
local notation "G" => homogeneousSubmodule (Fin 2) ℚ
local notation "U" => (X (0 : Fin 2) : MvPolynomial (Fin 2) ℚ)
local notation "V" => (X (1 : Fin 2) : MvPolynomial (Fin 2) ℚ)
private theorem properCompatDegU : U ∈ G 1 := isHomogeneous_X _ _
private theorem properCompatDegV : V ∈ G 1 := isHomogeneous_X _ _

private theorem coord_ext {A B : Type} [CommRing A] [CommRing B]
    (e : A ≃+* Polynomial ℚ) (a : A) (ha : e a = Polynomial.X)
    (f g : A →+* B) (h : f a = g a) : f = g := by
  have hh : f.comp e.symm.toRingHom = g.comp e.symm.toRingHom := by
    apply Polynomial.ringHom_ext
    · intro r
      exact DFunLike.congr_fun (Subsingleton.elim
        ((f.comp e.symm.toRingHom).comp Polynomial.C)
        ((g.comp e.symm.toRingHom).comp Polynomial.C)) r
    · change f (e.symm Polynomial.X) = g (e.symm Polynomial.X)
      rw [← ha, e.symm_apply_apply, h]
  exact RingHom.ext fun z => by
    simpa using DFunLike.congr_fun hh (e z)

private theorem lift_coord {A D B : Type} [CommRing A] [CommRing D] [CommRing B]
    [Algebra A D] (a : A) [IsLocalization.Away a D]
    (f : A →+* B) (h : IsUnit (f a)) :
    ∃ l : D →+* B, l.comp (algebraMap A D) = f := by
  have hh (s : Submonoid.powers a) : IsUnit (f s.val) := by
    obtain ⟨n, hn⟩ := s.property
    rw [← hn, map_pow]
    exact h.pow n
  refine ⟨IsLocalization.lift (S := D) hh, ?_⟩
  exact RingHom.ext fun z => IsLocalization.lift_eq hh z

theorem legendre_coords_compat :
    glueLeft ≫ chartProjection false ≫
      Spec.map (CommRingCat.ofHom legendre473_chart_equiv.toRingHom) ≫
        Proj.awayι G V properCompatDegV (by decide) =
    glueRight ≫ chartProjection true ≫
      Spec.map (CommRingCat.ofHom legendre473_chart_zero_equiv.toRingHom) ≫
        Proj.awayι G U properCompatDegU (by decide) := by
  let f := (Polynomial.aeval (invX false) : Polynomial ℚ →ₐ[ℚ] Overlap false).toRingHom.comp
    legendre473_chart_zero_equiv.toRingHom
  let g := (Polynomial.aeval (ox false) : Polynomial ℚ →ₐ[ℚ] Overlap false).toRingHom.comp
    legendre473_chart_equiv.toRingHom
  let m := awayMap (f := U) G properCompatDegV (rfl : U * V = U * V)
  let n := awayMap (f := V) G properCompatDegU (mul_comm U V)
  letI := m.toAlgebra
  letI := Away.isLocalization_mul properCompatDegU properCompatDegV (rfl : U * V = U * V) (by decide : (1 : ℕ) ≠ 0)
  have hunit : IsUnit (f (Away.isLocalizationElem properCompatDegU properCompatDegV)) := by
    change IsUnit (Polynomial.aeval (invX false)
      (legendre473_chart_zero_equiv (Away.isLocalizationElem properCompatDegU properCompatDegV)))
    rw [legendre473_chart_zero_localization_X, Polynomial.aeval_X]
    exact ⟨⟨invX false, ox false, (mul_comm _ _).trans (ox_invX false), ox_invX false⟩, rfl⟩
  obtain ⟨l, hl⟩ := lift_coord (D := Away G (U * V)) _ f hunit
  change l.comp m = f at hl
  let zU : Away G U := Away.mk G properCompatDegU 1 V (by rw [one_smul]; exact properCompatDegV)
  let zV : Away G V := Away.mk G properCompatDegV 1 U (by rw [one_smul]; exact properCompatDegU)
  have hU : legendre473_chart_zero_equiv zU = Polynomial.X := legendre473_chart_zero_X
  have hV : legendre473_chart_equiv zV = Polynomial.X := legendre473_chart_one_X
  have hg : l.comp n = g := by
    apply coord_ext legendre473_chart_equiv zV hV
    have hfrac : m zU * n zV = 1 := properFraction_mul
    have hprod : (l.comp m) zU * (l.comp n) zV = 1 := by
      change l (m zU) * l (n zV) = 1
      rw [← map_mul, hfrac, map_one]
    have hf : f zU = invX false := by
      change Polynomial.aeval (invX false) (legendre473_chart_zero_equiv zU) = _
      rw [hU, Polynomial.aeval_X]
    have hgz : g zV = ox false := by
      change Polynomial.aeval (ox false) (legendre473_chart_equiv zV) = _
      rw [hV, Polynomial.aeval_X]
    rw [hl, hf] at hprod
    calc
      (l.comp n) zV = 1 * (l.comp n) zV := (one_mul _).symm
      _ = (ox false * invX false) * (l.comp n) zV := by rw [ox_invX false]
      _ = ox false * (invX false * (l.comp n) zV) := mul_assoc _ _ _
      _ = ox false := by rw [hprod, mul_one]
      _ = g zV := hgz.symm
  have left : glueLeft ≫ chartProjection false =
      Spec.map (CommRingCat.ofHom
        (Polynomial.aeval (ox false) : Polynomial ℚ →ₐ[ℚ] Overlap false).toRingHom) := by
    unfold glueLeft chartProjection
    rw [← Spec.map_comp]
    apply congrArg Spec.map
    apply CommRingCat.hom_ext
    exact congrArg AlgHom.toRingHom (show
      (IsScalarTower.toAlgHom ℚ (Chart false) (Overlap false)).comp
        (Polynomial.aeval (x false) : Polynomial ℚ →ₐ[ℚ] Chart false) =
        Polynomial.aeval (ox false) by
          apply Polynomial.algHom_ext
          rw [AlgHom.comp_apply, Polynomial.aeval_X, Polynomial.aeval_X]
          rfl)
  have right : glueRight ≫ chartProjection true =
      Spec.map (CommRingCat.ofHom
        (Polynomial.aeval (invX false) : Polynomial ℚ →ₐ[ℚ] Overlap false).toRingHom) := by
    rw [glueRight, Category.assoc]
    exact chartProjection_transition_spec false
  rw [← Category.assoc glueLeft, left, ← Category.assoc glueRight, right]
  change (Spec.map _ ≫ Spec.map _ ≫ _) = (Spec.map _ ≫ Spec.map _ ≫ _)
  rw [← Category.assoc, ← Spec.map_comp, ← CommRingCat.ofHom_comp,
    ← Category.assoc (Spec.map _) (Spec.map _), ← Spec.map_comp, ← CommRingCat.ofHom_comp]
  change Spec.map (CommRingCat.ofHom g) ≫ _ = Spec.map (CommRingCat.ofHom f) ≫ _
  rw [← hg, ← hl, CommRingCat.ofHom_comp, CommRingCat.ofHom_comp,
    Spec.map_comp, Spec.map_comp, Category.assoc, Category.assoc]
  unfold n m
  rw [Proj.SpecMap_awayMap_awayι, Proj.SpecMap_awayMap_awayι]

end Q473.Legendre473



