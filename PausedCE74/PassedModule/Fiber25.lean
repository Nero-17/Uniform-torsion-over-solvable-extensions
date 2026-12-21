import Fiber24
open AlgebraicGeometry CategoryTheory
namespace Cartier473

set_option backward.isDefEq.respectTransparency false in
theorem fiber_image25 {X P : Scheme.{0}} (i : X ⟶ P) [IsClosedImmersion i]
    (U : P.affineOpens) {R : Type*} [CommRing R] (q : R →+* Γ(P,U.1))
    (I : Ideal R) (e : (Γ(P,U.1) ⧸ Ideal.map q I) ≃+* Γ(X,i ⁻¹ᵁ U.1))
    (comm : ∀ x, e (Ideal.Quotient.mk (Ideal.map q I) x) = i.app U.1 x) :
    Ideal.map q I = i.ker.ideal U := by
  exact (presented_kernel24 (i.app U.1).hom _ e comm).trans (i.ker_apply U).symm

end Cartier473
