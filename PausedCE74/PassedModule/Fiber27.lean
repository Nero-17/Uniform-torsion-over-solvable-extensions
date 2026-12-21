import Fiber26
import Lower12
open AlgebraicGeometry CategoryTheory
namespace Cartier473

/-- A descent of the universal coordinates provides the inverse to the quotient map. -/
theorem quotient_section27 {A B : Type*} [CommRing A] [CommRing B]
    (q : A →+* B) (surj : Function.Surjective q) (I : Ideal A)
    (vanish : I ≤ RingHom.ker q) (r : B →+* A ⧸ I)
    (desc : ∀ a, r (q a) = Ideal.Quotient.mk I a) :
    ∃ e : (A ⧸ I) ≃+* B, ∀ a, e (Ideal.Quotient.mk I a) = q a := by
  let f := Ideal.Quotient.lift I q vanish
  have hf : ∀ a, f (Ideal.Quotient.mk I a) = q a := fun _ => rfl
  have left : Function.LeftInverse r f := by
    intro x
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
    rw [hf, desc]
  have onto : Function.Surjective f := by
    intro b
    obtain ⟨a, rfl⟩ := surj b
    exact ⟨_, hf a⟩
  exact ⟨RingEquiv.ofBijective f ⟨left.injective, onto⟩, hf⟩

set_option backward.isDefEq.respectTransparency false in
theorem fiber_chart27 {X P : Scheme.{0}} (i : X ⟶ P) [IsClosedImmersion i]
    (U : P.affineOpens) {R : Type*} [CommRing R] (q : R →+* Γ(P,U.1))
    (J : Ideal R) (vanish : Ideal.map q J ≤ RingHom.ker (i.app U.1).hom)
    (r : Γ(X,i ⁻¹ᵁ U.1) →+* (Γ(P,U.1) ⧸ Ideal.map q J))
    (desc : ∀ a, r (i.app U.1 a) = Ideal.Quotient.mk (Ideal.map q J) a) :
    Ideal.map q J = i.ker.ideal U := by
  obtain ⟨e, he⟩ := quotient_section27 (i.app U.1).hom (i.app_surjective U.1 U.2)
    (Ideal.map q J) vanish r desc
  exact fiber_image25 i U q J e he

open scoped Pointwise in
theorem lower_chart27 {A B : Type*} [CommRing A] [CommRing B] [DecidableEq A]
    (q : A →+* B) (J : Ideal A) (r : B →+* (A ⧸ J))
    (desc : ∀ a, r (q a) = Ideal.Quotient.mk J a)
    (g : Finset A) (N : ℕ) (h : A) (c : A → A)
    (eq : q h = q (∑ x ∈ g ^ (2 * N), c x * x)) :
    Ideal.span ({h} : Set A) ⊔ J ≤ Ideal.span (↑g : Set A) ^ (2 * N) ⊔ J := by
  apply chart_lower12 J g N h c
  apply Ideal.Quotient.eq_zero_iff_mem.mp
  rw [← desc, map_sub, eq, sub_self, map_zero]

end Cartier473
