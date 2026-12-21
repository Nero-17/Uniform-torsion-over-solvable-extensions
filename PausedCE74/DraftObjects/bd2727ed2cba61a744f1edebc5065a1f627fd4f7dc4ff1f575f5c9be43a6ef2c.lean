import Mathlib
namespace Cartier473
theorem chartKernel105 {A B : Type*} [CommRing A] [CommRing B]
    (q : A →+* B) (sq : Function.Surjective q) (J : Ideal A) :
    Ideal.map q (J ⊔ RingHom.ker q) = Ideal.map q J ∧
    ∃ v : B →+* (A ⧸ (J ⊔ RingHom.ker q)),
      ∀ a, v (q a) = Ideal.Quotient.mk (J ⊔ RingHom.ker q) a := by
  constructor
  · apply le_antisymm
    · apply Ideal.map_le_iff_le_comap.mpr
      refine sup_le Ideal.le_comap_map ?_
      intro x hx
      change q x ∈ Ideal.map q J
      rw [show q x = 0 from hx]
      exact Ideal.zero_mem _
    · exact Ideal.map_mono le_sup_left
  · let u := Ideal.Quotient.mk (J ⊔ RingHom.ker q)
    have h : RingHom.ker q ≤ RingHom.ker u := by
      intro x hx
      exact Ideal.Quotient.eq_zero_iff_mem.mpr
        ((show RingHom.ker q ≤ J ⊔ RingHom.ker q from le_sup_right) hx)
    let v := Ideal.Quotient.lift (RingHom.ker q) u h
    let e := RingHom.quotientKerEquivOfSurjective q sq
    refine ⟨v.comp e.symm.toRingHom, ?_⟩
    intro a
    change v (e.symm (e (Ideal.Quotient.mk (RingHom.ker q) a))) = _
    rw [e.symm_apply_apply]
    rfl
end Cartier473
