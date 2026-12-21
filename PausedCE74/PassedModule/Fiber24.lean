import Mathlib
open AlgebraicGeometry CategoryTheory
namespace Cartier473

noncomputable def closedQuotient24 {X P : Scheme.{0}} (i : X ⟶ P)
    [IsClosedImmersion i] (U : P.affineOpens) :
    (Γ(P, U.1) ⧸ RingHom.ker (i.app U.1).hom) ≃+* Γ(X, i ⁻¹ᵁ U.1) :=
  RingHom.quotientKerEquivOfSurjective (show Function.Surjective (i.app U.1).hom from i.app_surjective U.1 U.2)

theorem presented_kernel24 {R S : Type*} [CommRing R] [CommRing S]
    (q : R →+* S) (I : Ideal R) (e : (R ⧸ I) ≃+* S)
    (comm : ∀ x, e (Ideal.Quotient.mk I x) = q x) :
    I = RingHom.ker q := by
  ext x
  rw [RingHom.mem_ker, ← comm, ← map_zero e, e.injective.eq_iff,
    Ideal.Quotient.eq_zero_iff_mem]

end Cartier473

