import GermInj04
import GermLocal04
import Cartier473Join

open AlgebraicGeometry

namespace Cartier473

set_option backward.isDefEq.respectTransparency false in
theorem germ_join04 {X : Scheme.{0}} (I : X.IdealSheafData)
    (N : ℕ) (hN : 0 < N) (U : X.affineOpens)
    {R : Type*} [CommRing R] (J : Ideal R) (h : R)
    (e : (R ⧸ J) ≃+* Γ(X, U.1))
    (hc : {x : R | h * x ∈ J} = (J : Set R))
    (hp : (I ^ (2 * N)).ideal U = Ideal.span {e (Ideal.Quotient.mk J h)})
    (x : X) (hx : x ∈ U.1) (V : X.affineOpens) (hv : x ∈ V.1) :
    ∃ a : X.presheaf.stalk x,
      Ideal.map (X.presheaf.germ V.1 x hv).hom (I.ideal V) = Ideal.span {a} ∧
      Function.Injective (fun t : X.presheaf.stalk x => a * t) := by
  apply Q473Plus.Effect.Payload.HilbertGroup.cartier_of_power_local _
    (2 * N) (by omega) (X.presheaf.germ U.1 x hx (e (Ideal.Quotient.mk J h)))
  · exact germ_inj04 U _ (germ_local04 J h e hc) x hx
  · exact I.cartier473_germ_pow_span (U := U) (V := V) hx hv (2 * N) _ hp

end Cartier473
