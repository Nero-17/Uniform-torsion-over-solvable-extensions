import Kummer473IndicatorSpectrumPower2548
open AlgebraicGeometry CategoryTheory Opposite
open scoped Classical
namespace Q473.Kummer473

theorem indicatorSpectrumAffine2548 {X P : Scheme.{0}} (i : X ⟶ P)
    {U V W : P.affineOpens} (hu : W ≤ U) (hv : W ≤ V)
    {R S : Type} [CommRing R] [CommRing S]
    (q : R →+* P.presheaf.obj (op U.1)) (r : S →+* P.presheaf.obj (op V.1))
    (x E : R) (y F : S)
    (hE : E*E-E ∈ Ideal.span ({x} : Set R))
    (hF : F*F-F ∈ Ideal.span ({y} : Set S))
    (hx : Ideal.map q (Ideal.span {x}) = i.ker.ideal U)
    (hy : Ideal.map r (Ideal.span {y}) = i.ker.ideal V)
    (same : ∀ J : Ideal ((P.presheaf.obj (op W.1)) ⧸ i.ker.ideal W), J.IsPrime →
      (Ideal.Quotient.mk (i.ker.ideal W)
        (((P.presheaf.map (homOfLE (show W.1 ≤ U.1 from hu)).op).hom.comp q) E) ∈ J ↔
       Ideal.Quotient.mk (i.ker.ideal W)
        (((P.presheaf.map (homOfLE (show W.1 ≤ V.1 from hv)).op).hom.comp r) F) ∈ J))
    (n : ℕ) :
    Ideal.map ((P.presheaf.map (homOfLE (show W.1 ≤ U.1 from hu)).op).hom.comp q)
      ((Ideal.span {x} ⊔ Ideal.span {1 - E}) ^ n) =
    Ideal.map ((P.presheaf.map (homOfLE (show W.1 ≤ V.1 from hv)).op).hom.comp r)
      ((Ideal.span {y} ⊔ Ideal.span {1 - F}) ^ n) := by
  exact indicatorSpectrumPower2548 _ _ (i.ker.ideal W) x E y F
    (Cartier473.imageNat76 i hu q (Ideal.span {x}) hx)
    (Cartier473.imageNat76 i hv r (Ideal.span {y}) hy) hE hF same n

end Q473.Kummer473
