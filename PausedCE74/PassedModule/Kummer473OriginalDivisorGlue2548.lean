import Kummer473MarkedSupport2548
open AlgebraicGeometry CategoryTheory Opposite
open scoped Classical
namespace Q473.Kummer473

theorem originalDivisorGlue2548 {X P : Scheme.{0}} (i : X ⟶ P)
    {U V W : P.affineOpens} (hu : W ≤ U) (hv : W ≤ V)
    {R S : Type} [CommRing R] [CommRing S]
    (q : R →+* P.presheaf.obj (op U.1)) (r : S →+* P.presheaf.obj (op V.1))
    (x E : R) (y F : S)
    (hE : E*E-E ∈ Ideal.span ({x} : Set R))
    (hF : F*F-F ∈ Ideal.span ({y} : Set S))
    (hx : Ideal.map q (Ideal.span {x}) = i.ker.ideal U)
    (hy : Ideal.map r (Ideal.span {y}) = i.ker.ideal V)
    (J : Ideal (P.presheaf.obj (op W.1)))
    (left : ∀ Q : PrimeSpectrum (P.presheaf.obj (op W.1)), i.ker.ideal W ≤ Q.asIdeal →
      (Ideal.map ((P.presheaf.map (homOfLE (show W.1 ≤ U.1 from hu)).op).hom.comp q)
        (Ideal.span {x} ⊔ Ideal.span {1-E}) ≤ Q.asIdeal ↔ J ≤ Q.asIdeal))
    (right : ∀ Q : PrimeSpectrum (P.presheaf.obj (op W.1)), i.ker.ideal W ≤ Q.asIdeal →
      (Ideal.map ((P.presheaf.map (homOfLE (show W.1 ≤ V.1 from hv)).op).hom.comp r)
        (Ideal.span {y} ⊔ Ideal.span {1-F}) ≤ Q.asIdeal ↔ J ≤ Q.asIdeal))
    (n : ℕ) :
    Ideal.map ((P.presheaf.map (homOfLE (show W.1 ≤ U.1 from hu)).op).hom.comp q)
      ((Ideal.span {x} ⊔ Ideal.span {1 - E}) ^ n) =
    Ideal.map ((P.presheaf.map (homOfLE (show W.1 ≤ V.1 from hv)).op).hom.comp r)
      ((Ideal.span {y} ⊔ Ideal.span {1 - F}) ^ n) := by
  refine indicatorCommonMark2548 i hu hv q r x E y F hE hF hx hy
    {Q | J ≤ Q.asIdeal} ?_ ?_ n
  · intro Q hQ
    exact (originalSupportMark2548 _ x E hE (i.ker.ideal W)
      (Cartier473.imageNat76 i hu q (Ideal.span {x}) hx) Q hQ).trans (left Q hQ)
  · intro Q hQ
    exact (originalSupportMark2548 _ y F hF (i.ker.ideal W)
      (Cartier473.imageNat76 i hv r (Ideal.span {y}) hy) Q hQ).trans (right Q hQ)

end Q473.Kummer473
