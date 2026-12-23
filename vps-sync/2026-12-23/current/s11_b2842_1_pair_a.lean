import Mathlib
namespace Q473.B2842A
open CategoryTheory AlgebraicGeometry Opposite IsLocalRing
noncomputable section
variable {K : Type} [Field K] {X : Scheme.{0}} [IsIntegral X]
  (π : X ⟶ Spec (CommRingCat.of K))

def baseRing (V : X.Opens) : K →+* Γ(X,V) :=
  ((Scheme.ΓSpecIso (.of K)).inv ≫ π.appTop ≫ X.presheaf.map (homOfLE le_top).op).hom

@[instance_reducible] def baseField : Algebra K X.functionField :=
  ((X.germToFunctionField ⊤).hom.comp (baseRing π ⊤)).toAlgebra

set_option backward.isDefEq.respectTransparency false in
theorem generic_base_map :
    letI := baseField π
    X.fromSpecStalk (genericPoint X) ≫ π =
      Spec.map (CommRingCat.ofHom (algebraMap K X.functionField)) := by
  let := baseField π
  have h : CommRingCat.ofHom (algebraMap K X.functionField) =
      (Scheme.ΓSpecIso (.of K)).inv ≫ π.appTop ≫ X.presheaf.germ ⊤ (genericPoint X) trivial := by
    change (((Scheme.ΓSpecIso (.of K)).inv ≫ π.appTop ≫
      X.presheaf.map (homOfLE (le_top : (⊤ : X.Opens) ≤ ⊤)).op) ≫
      X.presheaf.germ ⊤ (genericPoint X) trivial) = _
    simp
  rw [h, Spec.map_comp, Spec.map_comp, ← Scheme.fromSpecStalk_toSpecΓ,
    Category.assoc, Category.assoc, ← Scheme.toSpecΓ_naturality_assoc]
  simp

set_option backward.isDefEq.respectTransparency false in
theorem proper_generic_lift [IsProper π] (O : ValuationSubring X.functionField) :
    letI := baseField π
    (∀ a : K, algebraMap K X.functionField a ∈ O) →
    ∃ g : Spec (CommRingCat.of O) ⟶ X,
      Spec.map (CommRingCat.ofHom (algebraMap O X.functionField)) ≫ g =
        X.fromSpecStalk (genericPoint X) := by
  let := baseField π
  intro ho
  let b : K →+* O := (algebraMap K X.functionField).codRestrict O ho
  have sq : CommSq (X.fromSpecStalk (genericPoint X))
      (Spec.map (CommRingCat.ofHom (algebraMap O X.functionField))) π
      (Spec.map (CommRingCat.ofHom b)) := by
    constructor
    rw [generic_base_map π, ← Spec.map_comp]
    rfl
  have hc : UniversallyClosed π := inferInstance
  rw [UniversallyClosed.eq_valuativeCriterion] at hc
  have hl := hc.1 (⟨O, X.functionField, _, _, sq⟩ : ValuativeCommSq π)
  have : sq.HasLift := hl
  exact ⟨sq.lift, sq.fac_left⟩
variable {R T : Type} [CommRing R] [CommRing T] (j : Spec (CommRingCat.of R) ⟶ X) {U : X.Opens}
  (hj : ⊤ ≤ j ⁻¹ᵁ U)
def chartScalar (r : Γ(X,U)) : R :=
  (Scheme.ΓSpecIso (.of R)).hom (j.appLE U ⊤ hj r)
variable (x : Spec (CommRingCat.of R) ⟶ X)
theorem scalar_change {V : X.Opens} (h : ⊤ ≤ x ⁻¹ᵁ V) (s : Γ(X,V)) (f : R →+* T)
    (h' : ⊤ ≤ (Spec.map (CommRingCat.ofHom f) ≫ x) ⁻¹ᵁ V) :
    f (chartScalar x h s) = chartScalar (Spec.map (CommRingCat.ofHom f) ≫ x) h' s := by
  let m := Spec.map (CommRingCat.ofHom f)
  have e := Scheme.Hom.appLE_comp_appLE m x V ⊤ ⊤ h le_rfl
  rw [show m.appLE ⊤ ⊤ le_rfl = m.appTop from m.appLE_eq_app] at e
  have eq := congrArg (fun k => k ≫ (Scheme.ΓSpecIso (.of T)).hom) e
  unfold m at eq
  rw [Category.assoc,Scheme.ΓSpecIso_naturality] at eq
  exact ConcreteCategory.congr_hom eq s


set_option backward.isDefEq.respectTransparency false in
theorem generic_scalar (V : X.Opens) [Nonempty V]
    (h : ⊤ ≤ (X.fromSpecStalk (genericPoint X)) ⁻¹ᵁ V) (s : Γ(X,V)) :
    chartScalar (R := X.functionField) (X.fromSpecStalk (genericPoint X)) h s =
      X.germToFunctionField V s := by
  have hv : genericPoint X ∈ V :=
    ((genericPoint_spec X).mem_open_set_iff V.isOpen).mpr (by simpa using ‹Nonempty V›)
  unfold chartScalar Scheme.Hom.appLE Scheme.germToFunctionField
  rw [← ConcreteCategory.comp_apply, Scheme.fromSpecStalk_app hv]
  simp only [Category.assoc]
  have e : (homOfLE (le_top : (X.fromSpecStalk (genericPoint X) ⁻¹ᵁ V) ≤ ⊤)).op ≫ (homOfLE h).op = 𝟙 _ := Subsingleton.elim _ _
  erw [← Category.assoc ((Spec (X.presheaf.stalk (genericPoint X))).presheaf.map (homOfLE (le_top : (X.fromSpecStalk (genericPoint X) ⁻¹ᵁ V) ≤ ⊤)).op), ← Functor.map_comp, e, CategoryTheory.Functor.map_id, Category.id_comp, Iso.inv_hom_id, Category.comp_id]

set_option backward.isDefEq.respectTransparency false in
theorem proper_center [IsProper π] (O : ValuationSubring X.functionField) :
    letI := baseField π
    (∀ a : K, algebraMap K X.functionField a ∈ O) →
    ∃ g : Spec (CommRingCat.of O) ⟶ X,
      Spec.map (CommRingCat.ofHom (algebraMap O X.functionField)) ≫ g =
        X.fromSpecStalk (genericPoint X) ∧
      Function.Injective (Scheme.stalkClosedPointTo g).hom := by
  let := baseField π
  intro ho
  obtain ⟨g,hg⟩ := proper_generic_lift π O ho
  refine ⟨g,hg,?_⟩
  let F := (Scheme.stalkClosedPointTo g).hom
  have hz : ∀ z, F z = 0 → z = 0 := by
    intro z
    obtain ⟨V,hV,s,rfl⟩ := X.presheaf.exists_germ_eq (x := g (closedPoint O)) z
    intro hs
    letI : Nonempty V := ⟨⟨_,hV⟩⟩
    have hu : ⊤ ≤ g ⁻¹ᵁ V := (Scheme.preimage_eq_top_of_closedPoint_mem g hV).ge
    have he : F (X.presheaf.germ V _ hV s) = chartScalar g hu s :=
      ConcreteCategory.congr_hom (Scheme.germ_stalkClosedPointTo g V hV) s
    have ht : ⊤ ≤ (Spec.map (CommRingCat.ofHom (algebraMap O X.functionField)) ≫ g) ⁻¹ᵁ V :=
      fun p _ => hu (show Spec.map (CommRingCat.ofHom (algebraMap O X.functionField)) p ∈
        (⊤ : (Spec (CommRingCat.of O)).Opens) from trivial)
    have e := scalar_change g hu s (algebraMap O X.functionField) ht
    simp only [hg] at e
    rw [generic_scalar, ← he, hs, map_zero] at e
    have hv : genericPoint X ∈ V :=
      ((genericPoint_spec X).mem_open_set_iff V.isOpen).mpr (by simpa using ‹Nonempty V›)
    have sz : s = 0 := by
      apply germ_injective_of_isIntegral X (genericPoint X) hv
      rw [map_zero]
      exact e.symm
    rw [sz, map_zero]
  intro a b hab
  apply sub_eq_zero.mp
  apply hz
  rw [map_sub]
  exact sub_eq_zero.mpr hab
end
end Q473.B2842A
