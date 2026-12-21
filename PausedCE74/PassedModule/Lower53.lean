import Mathlib
namespace Cartier473
theorem return_via_relations53 {A R B : Type*} [CommRing A] [CommRing R] [CommRing B]
    (I : Ideal A) (f : A →+* B) (relations : Ideal R)
    (s : Set R) (gen : Ideal.span s = relations)
    (presentation : (R ⧸ relations) ≃+* B)
    (eval : R →+* A ⧸ I) (vanish : ∀ x ∈ s, eval x = 0)
    (lift : A → R)
    (chart : ∀ x, presentation (Ideal.Quotient.mk relations (lift x)) = f x)
    (compat : ∀ x, eval (lift x) = Ideal.Quotient.mk I x) :
    ∃ back : B →+* A ⧸ I, ∀ x, back (f x) = Ideal.Quotient.mk I x := by
  have kill : relations ≤ RingHom.ker eval := by
    rw [← gen]
    exact Ideal.span_le.mpr (fun x hx => RingHom.mem_ker.mpr (vanish x hx))
  let ret := Ideal.Quotient.lift relations eval kill
  refine ⟨ret.comp presentation.symm.toRingHom, ?_⟩
  intro x
  change ret (presentation.symm (f x)) = _
  rw [← chart x, RingEquiv.symm_apply_apply]
  exact compat x
end Cartier473
