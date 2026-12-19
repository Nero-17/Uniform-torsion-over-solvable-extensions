import Q473Plus.Effect.PushoutMem
namespace Q473Plus.Effect.Payload
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
noncomputable section
variable {B Y : Scheme.{0}} [IsAffine B] (U : Y.Opens)

theorem product_mem (hu : IsAffineOpen U)
    (R : Subring Γ(B ⨯ Y, (prod.snd : B ⨯ Y ⟶ Y) ⁻¹ᵁ U))
    (hl : ∀ b : Γ(B,⊤), (B ⨯ Y).presheaf.map (homOfLE le_top).op
      ((prod.fst : B ⨯ Y ⟶ B).appTop b) ∈ R)
    (hr : ∀ c : Γ(Y,U), (prod.snd : B ⨯ Y ⟶ Y).app U c ∈ R)
    (x : Γ(B ⨯ Y, (prod.snd : B ⨯ Y ⟶ Y) ⁻¹ᵁ U)) : x ∈ R := by
  let q : B ⨯ Y ⟶ Y := prod.snd
  let V := q ⁻¹ᵁ U
  have hp := (isPullback_morphismRestrict q U).paste_vert
    (IsPullback.of_hasBinaryProduct' B Y).flip
  haveI : IsAffine U.toScheme := hu
  have po := isPushout_appTop_of_isPullback hp
  let T := R.comap V.topIso.hom.hom
  have hx : V.topIso.inv x ∈ T := by
    refine pushout_mem po T ?_ ?_ _
    · intro c
      change V.topIso.hom ((q ∣_ U).appTop c) ∈ R
      rw [← Scheme.Hom.resLE_eq_morphismRestrict,Scheme.Hom.appTop,
        Scheme.Hom.resLE_app_top,Scheme.Hom.appLE_eq_app]
      rw [← ConcreteCategory.comp_apply,Category.assoc,Category.assoc,Iso.inv_hom_id,Category.comp_id]
      exact hr (U.topIso.hom c)
    · intro b
      change V.topIso.hom ((V.ι ≫ prod.fst).appTop b) ∈ R
      rw [Scheme.Hom.comp_appTop,Scheme.Opens.ι_appTop,Scheme.Opens.topIso_hom]
      erw [← ConcreteCategory.comp_apply,Category.assoc,← Functor.map_comp]
      exact hl b
  change V.topIso.hom (V.topIso.inv x) ∈ R at hx
  rw [← ConcreteCategory.comp_apply,Iso.inv_hom_id] at hx
  exact hx
end
end Q473Plus.Effect.Payload
