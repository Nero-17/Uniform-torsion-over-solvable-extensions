import Q473Plus.Effect.ProperCut
import Q473Plus.Effect.CommonPortal
namespace Q473Plus.Effect.Payload
open CategoryTheory AlgebraicGeometry Atlas
variable {X : Scheme.{0}} {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω]
    (π : X ⟶ Spec (CommRingCat.of K)) (y : Spec (CommRingCat.of Ω) ⟶ X)
    (hy : y ≫ π = Spec.map (CommRingCat.ofHom (algebraMap K Ω)))
    {U : X.Opens} (h : ⊤ ≤ y ⁻¹ᵁ U)

include hy in
theorem scalar_base_change (a : K) :
    chartScalar y h (baseRing π U a) = algebraMap K Ω a := by
  have eq : X.presheaf.map (homOfLE (le_top : U ≤ ⊤)).op ≫ y.appLE U ⊤ h = y.appTop := by
    erw [Scheme.Hom.map_appLE,Scheme.Hom.appLE_eq_app]
  have e : (Scheme.ΓSpecIso (.of K)).inv ≫ π.appTop ≫
      X.presheaf.map (homOfLE (le_top : U ≤ ⊤)).op ≫ y.appLE U ⊤ h ≫
      (Scheme.ΓSpecIso (.of Ω)).hom = CommRingCat.ofHom (algebraMap K Ω) := by
    rw [← Category.assoc _ (y.appLE U ⊤ h),eq,← Category.assoc π.appTop,
      ← Scheme.Hom.comp_appTop,hy,Scheme.ΓSpecIso_naturality]
    simp
  exact ConcreteCategory.congr_hom e a

include hy in
theorem scalar_equation {n : ℕ} (z : Fin n → Γ(X,U)) (p : Formula K (Fin n)) :
    letI := (baseRing π U).toAlgebra
    chartScalar y h (chartExpression z p) =
      MvPolynomial.eval (fun i => chartScalar y h (z i)) (p.poly (algebraMap K Ω)) := by
  let := (baseRing π U).toAlgebra
  induction p with
  | coeff a =>
    rw [Formula.poly,MvPolynomial.eval_C]
    exact scalar_base_change π y hy h a
  | var i => simp [Formula.poly,chartExpression]
  | sub a b ha hb | add a b ha hb | mul a b ha hb =>
    simp only [Formula.poly,chartExpression,map_add,map_sub,map_mul,chartScalar] at *
    rw [ha,hb]

theorem scalar_basicOpen_iff (s : Γ(X,U)) :
    y ⁻¹ᵁ X.basicOpen s = ⊥ ↔ chartScalar y h s = 0 := by
  have he : y ⁻¹ᵁ X.basicOpen s = PrimeSpectrum.basicOpen (chartScalar y h s) := by
    unfold chartScalar
    rw [Scheme.preimage_basicOpen,← basicOpen_eq_of_affine']
    unfold Scheme.Hom.appLE
    rw [ConcreteCategory.comp_apply,Scheme.basicOpen_res]
    simp
  rw [he]
  exact (PrimeSpectrum.basicOpen_eq_bot_iff (chartScalar y h s)).trans isNilpotent_iff_eq_zero
end Q473Plus.Effect.Payload
