import Mathlib
open AlgebraicGeometry CategoryTheory AlgebraicGeometry.Scheme.IdealSheafData
namespace Cartier473

theorem sectionQuotient135 {A B : Type*} [CommRing A] [CommRing B]
    (q : A →+* B) (I : Ideal A) (hs : Function.Surjective q) (hk : RingHom.ker q = I) :
    ∃ e : (A ⧸ I) ≃+* B, ∀ x, e (Ideal.Quotient.mk I x) = q x := by
  subst I
  let f := Ideal.Quotient.lift (RingHom.ker q) q (fun _ h => RingHom.mem_ker.mp h)
  have hf : Function.Bijective f := by
    constructor
    · intro x y h
      obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
      obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective y
      apply Ideal.Quotient.eq.mpr
      rw [RingHom.mem_ker, map_sub, sub_eq_zero]
      exact h
    · intro y
      obtain ⟨x, rfl⟩ := hs y
      exact ⟨Ideal.Quotient.mk _ x, rfl⟩
  exact ⟨RingEquiv.ofBijective f hf, fun _ => rfl⟩

set_option backward.isDefEq.respectTransparency false in
theorem thickening135 {X : Scheme.{0}} (I : X.IdealSheafData) (n : ℕ)
    (U : X.affineOpens) :
    ∃ e : (Γ(X,U.1) ⧸ (I.ideal U) ^ n) ≃+*
        Γ((I ^ n).subscheme, (I ^ n).subschemeι ⁻¹ᵁ U.1),
      ∀ x, e (Ideal.Quotient.mk ((I.ideal U) ^ n) x) =
        ((I ^ n).subschemeι.app U.1).hom x := by
  apply sectionQuotient135 ((I ^ n).subschemeι.app U.1).hom _
    ((I ^ n).subschemeι.app_surjective U.1 U.2)
  rw [← (I ^ n).subschemeι.ker_apply U, ker_subschemeι]
  rfl
end Cartier473
