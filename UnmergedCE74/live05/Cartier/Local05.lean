import GermLocal04
import GermJoin04
import Mathlib.RingTheory.Ideal.Quotient.Operations

namespace Cartier473

/-- The affine chart presentation itself determines the quotient equivalence. -/
theorem local05 {R S : Type*} [CommRing R] [CommRing S]
    (q : R →+* S) (surj : Function.Surjective q) (h : R)
    (hc : {x : R | h * x ∈ RingHom.ker q} = (RingHom.ker q : Set R)) :
    Function.Injective (fun t : S => q h * t) := by
  let e := RingHom.quotientKerEquivOfSurjective q surj
  have he : e (Ideal.Quotient.mk (RingHom.ker q) h) = q h := by rfl
  rw [← he]
  exact germ_local04 (RingHom.ker q) h e hc

theorem local05_of_ker {R S : Type*} [CommRing R] [CommRing S]
    (q : R →+* S) (surj : Function.Surjective q) (J : Ideal R) (h : R)
    (hk : RingHom.ker q = J) (hc : {x : R | h * x ∈ J} = (J : Set R)) :
    Function.Injective (fun t : S => q h * t) := by
  apply local05 q surj h
  rw [hk]
  exact hc

open AlgebraicGeometry

set_option backward.isDefEq.respectTransparency false in
theorem local05_join {X : Scheme.{0}} (I : X.IdealSheafData)
    (N : ℕ) (hN : 0 < N) (U : X.affineOpens)
    {R : Type*} [CommRing R] (q : R →+* Γ(X, U.1))
    (surj : Function.Surjective q) (h : R)
    (hc : {x : R | h * x ∈ RingHom.ker q} = (RingHom.ker q : Set R))
    (hp : (I ^ (2 * N)).ideal U = Ideal.span {q h})
    (x : X) (hx : x ∈ U.1) (V : X.affineOpens) (hv : x ∈ V.1) :
    ∃ a : X.presheaf.stalk x,
      Ideal.map (X.presheaf.germ V.1 x hv).hom (I.ideal V) = Ideal.span {a} ∧
      Function.Injective (fun t : X.presheaf.stalk x => a * t) := by
  exact germ_join04 I N hN U (RingHom.ker q) h
    (RingHom.quotientKerEquivOfSurjective q surj) hc hp x hx V hv

end Cartier473
