import Mathlib
open AlgebraicGeometry CategoryTheory
namespace Cartier473

theorem divisor_kernel99 {D X : Scheme.{0}} (d : D ⟶ X) (V : X.Opens)
    (s : Γ(X,V))
    (e : (Γ(X,V) ⧸ Ideal.span ({s} : Set Γ(X,V))) →+* Γ(D,d ⁻¹ᵁ V))
    (inj : Function.Injective e)
    (comm : ∀ b, e (Ideal.Quotient.mk (Ideal.span ({s} : Set Γ(X,V))) b) = d.app V b) :
    RingHom.ker (d.app V).hom = Ideal.span ({s} : Set Γ(X,V)) := by
  ext b
  rw [RingHom.mem_ker]
  change d.app V b = 0 ↔ _
  rw [← comm, ← map_zero e, inj.eq_iff, Ideal.Quotient.eq_zero_iff_mem]

theorem first_return99 {X P : Scheme.{0}} (i : X ⟶ P) (U : P.Opens)
    {R : Type*} [CommRing R] (q : R →+* Γ(P,U)) (J : Ideal R)
    (e : (R ⧸ J) ≃+* Γ(X,i ⁻¹ᵁ U))
    (comm : ∀ a, e (Ideal.Quotient.mk J a) = i.app U (q a)) :
    (∀ a ∈ J, i.app U (q a) = 0) ∧
    (∀ a, e.symm.toRingHom (i.app U (q a)) = Ideal.Quotient.mk J a) := by
  constructor
  · intro a ha
    rw [← comm, Ideal.Quotient.eq_zero_iff_mem.mpr ha, map_zero]
  · intro a
    rw [← comm]
    exact e.symm_apply_apply _

end Cartier473
