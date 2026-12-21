import Fiber28
namespace Cartier473
open MvPolynomial

theorem coordinates_inverse30 {ι k B : Type*} [CommRing k] [CommRing B]
    (q : MvPolynomial ι k →+* B) (surj : Function.Surjective q)
    (J : Ideal (MvPolynomial ι k)) (vanish : J ≤ RingHom.ker q)
    (r : B →+* (MvPolynomial ι k ⧸ J))
    (coeff : ∀ c : k, r (q (C c)) = Ideal.Quotient.mk J (C c))
    (var : ∀ j : ι, r (q (X j)) = Ideal.Quotient.mk J (X j)) :
    ∃ e : (MvPolynomial ι k ⧸ J) ≃+* B,
      (∀ a, e (Ideal.Quotient.mk J a) = q a) ∧ (∀ b, e.symm b = r b) := by
  have heq : r.comp q = Ideal.Quotient.mk J := by
    apply MvPolynomial.ringHom_ext
    · exact coeff
    · exact var
  have desc : ∀ a, r (q a) = Ideal.Quotient.mk J a := fun a =>
    DFunLike.congr_fun heq a
  obtain ⟨e, he⟩ := quotient_section27 q surj J vanish r desc
  refine ⟨e, he, ?_⟩
  intro b
  obtain ⟨a, rfl⟩ := surj b
  rw [desc, ← he, e.symm_apply_apply]

end Cartier473
