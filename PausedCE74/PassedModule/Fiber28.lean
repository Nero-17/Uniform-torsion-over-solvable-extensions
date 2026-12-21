import Fiber27
open AlgebraicGeometry CategoryTheory
namespace Cartier473

theorem inverse_coordinates28 {A B : Type*} [CommRing A] [CommRing B]
    (q : A →+* B) (surj : Function.Surjective q) (J : Ideal A)
    (normal : A → A) (reduce : ∀ a, a - normal a ∈ J)
    (unique : ∀ a b, q a = q b → normal a = normal b) :
    ∃ r : B →+* (A ⧸ J), ∀ a, r (q a) = Ideal.Quotient.mk J a := by
  have vanish : RingHom.ker q ≤ RingHom.ker (Ideal.Quotient.mk J) := by
    intro a ha
    have he := unique a 0 ((RingHom.mem_ker.mp ha).trans (map_zero q).symm)
    have h := reduce a
    rw [he] at h
    apply RingHom.mem_ker.mpr
    apply Ideal.Quotient.eq_zero_iff_mem.mpr
    simpa only [sub_sub_sub_cancel_right, sub_zero] using J.sub_mem h (reduce 0)
  let e := RingHom.quotientKerEquivOfSurjective surj
  let f := Ideal.Quotient.lift (RingHom.ker q) (Ideal.Quotient.mk J) vanish
  refine ⟨f.comp e.symm.toRingHom, ?_⟩
  intro a
  change f (e.symm (e (Ideal.Quotient.mk (RingHom.ker q) a))) = _
  rw [e.symm_apply_apply]
  rfl

set_option backward.isDefEq.respectTransparency false in
theorem fiber_chart28 {X P : Scheme.{0}} (i : X ⟶ P) [IsClosedImmersion i]
    (U : P.affineOpens) {R : Type*} [CommRing R] (q : R →+* Γ(P,U.1))
    (J : Ideal R) (vanish : Ideal.map q J ≤ RingHom.ker (i.app U.1).hom)
    (normal : Γ(P,U.1) → Γ(P,U.1))
    (reduce : ∀ a, a - normal a ∈ Ideal.map q J)
    (unique : ∀ a b, i.app U.1 a = i.app U.1 b → normal a = normal b) :
    Ideal.map q J = i.ker.ideal U := by
  obtain ⟨r, hr⟩ := inverse_coordinates28 (i.app U.1).hom (i.app_surjective U.1 U.2)
    (Ideal.map q J) normal reduce unique
  exact fiber_chart27 i U q J vanish r hr

end Cartier473

