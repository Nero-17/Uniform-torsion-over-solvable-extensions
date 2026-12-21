import Mathlib
open CategoryTheory
namespace Cartier473
variable {A B : CommRingCat.{0}}

noncomputable def transitionMap132 (t : A ⟶ B) (I : Ideal A) (J : Ideal B)
    (h : Ideal.map t.hom I = J) : (A ⧸ I) →+* (B ⧸ J) :=
  Ideal.Quotient.lift I ((Ideal.Quotient.mk J).comp t.hom) (by
    intro a ha
    exact Ideal.Quotient.eq_zero_iff_mem.mpr ((Ideal.map_le_iff_le_comap.mp h.le) ha))

theorem transitionReverse132 (t : A ≅ B) (I : Ideal A) (J : Ideal B)
    (h : Ideal.map t.hom.hom I = J) : Ideal.map t.inv.hom J = I := by
  rw [← h, Ideal.map_map]
  change Ideal.map (t.hom ≫ t.inv).hom I = I
  rw [t.hom_inv_id]
  change Ideal.map (RingHom.id A) I = I
  simp

noncomputable def transitionIso132 (t : A ≅ B) (I : Ideal A) (J : Ideal B)
    (h : Ideal.map t.hom.hom I = J) : (A ⧸ I) ≃+* (B ⧸ J) where
  toFun := transitionMap132 t.hom I J h
  invFun := transitionMap132 t.inv J I (transitionReverse132 t I J h)
  left_inv := by
    intro x
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
    exact congrArg (Ideal.Quotient.mk I)
      (DFunLike.congr_fun (congrArg CommRingCat.Hom.hom t.hom_inv_id) a)
  right_inv := by
    intro y
    obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective y
    exact congrArg (Ideal.Quotient.mk J)
      (DFunLike.congr_fun (congrArg CommRingCat.Hom.hom t.inv_hom_id) b)
  map_mul' := map_mul (transitionMap132 t.hom I J h)
  map_add' := map_add (transitionMap132 t.hom I J h)

theorem transitionMk132 (t : A ≅ B) (I : Ideal A) (J : Ideal B)
    (h : Ideal.map t.hom.hom I = J) (a : A) :
    transitionIso132 t I J h (Ideal.Quotient.mk I a) =
      Ideal.Quotient.mk J (t.hom.hom a) := rfl
end Cartier473
