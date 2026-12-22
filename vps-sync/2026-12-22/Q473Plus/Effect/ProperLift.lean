import Q473Plus.Effect.ImageRing
import Mathlib.AlgebraicGeometry.ValuativeCriterion
namespace Q473Plus.Effect.Payload
open CategoryTheory AlgebraicGeometry Opposite
noncomputable section
variable {K : Type} [Field K] {X : Scheme.{0}} [IsIntegral X]
  (π : X ⟶ Spec (CommRingCat.of K))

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
end
end Q473Plus.Effect.Payload
